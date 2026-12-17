module

public import Positive_Trees.RCAPreservation
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M}

theorem weight_mono (hab : 1 ≤ a ∧ a ≤ b) : Monotone (ceil a b) := by
  intro n m h
  have hb := zero_lt_one.trans_le (hab.1.trans hab.2)
  exact (ceil_le hb).mpr ((mul_le_mul_of_nonneg_left h zero_le).trans ((ceil_le hb).mp le_rfl))

theorem weight_step (hab : 1 ≤ a ∧ a ≤ b) (n : M) :
    ceil a b (n+1) = ceil a b n ∨ ceil a b (n+1) = ceil a b n + 1 := by
  have hb := zero_lt_one.trans_le (hab.1.trans hab.2)
  rcases (weight_mono hab (le_self_add : n ≤ n+1)).eq_or_lt with eq|lt
  · exact Or.inl eq.symm
  right
  refine le_antisymm ((ceil_le hb).mpr ?_) (succ_le.mpr lt)
  rw [mul_add, mul_add, mul_one, mul_one]
  exact add_le_add ((ceil_le hb).mp le_rfl) hab.2

theorem weight_le (hab : 1 ≤ a ∧ a ≤ b) (n : M) : ceil a b n ≤ n :=
  (ceil_le (zero_lt_one.trans_le (hab.1.trans hab.2))).mpr
    (mul_le_mul_of_nonneg_right hab.2 zero_le)

theorem weight_zero (hab : 1 ≤ a ∧ a ≤ b) : ceil a b 0 = 0 :=
  le_antisymm (weight_le hab _) zero_le

theorem weight_grow (hab : 1 ≤ a ∧ a ≤ b) (j : M) : j ≤ ceil a b (b*j) := by
  have hb := zero_lt_one.trans_le (hab.1.trans hab.2)
  exact le_of_mul_le_mul_left ((le_mul_of_one_le_left zero_le hab.1).trans
    ((ceil_le hb).mp le_rfl)) hb

def W (a b G n : M) := E (G - ceil a b n)

theorem W_step {G n : M} (h : ceil a b (n+1) = ceil a b n + 1)
    (hl : ceil a b (n+1) ≤ G) : W a b G n = W a b G (n+1) + W a b G (n+1) := by
  unfold W
  rw [← two_mul, ← E_succ, h]
  congr 1
  rw [tsub_add_eq_add_tsub (h ▸ hl : ceil a b n + 1 ≤ G), add_tsub_add_eq_tsub_right]

def ready (a b k n : M) : Prop :=
  (k = 0 ∧ ceil a b (n+1) = ceil a b n) ∨ (k ≠ 0 ∧ k ≤ ceil a b (n+1))

open Classical

def seen (P : M → M → Prop) (i t : M) : Prop := ∃ j ≤ t, P i j

def dead : M := pair 0 0
def start : M := pair 1 0
def full : M := pair 2 0
def spine (i : M) := pair 3 i
def fork (i : M) := pair 4 i
def lo (i t : M) := pair 5 (pair i t)
def hi (i t : M) := pair 6 (pair i t)

noncomputable def left (a b k n z : M) : M :=
  if z = start then (if ready a b k n then spine 1 else start)
  else if ceil a b (n+1) = ceil a b n then z
  else if p₁ z = 3 then spine (p₂ z + 1)
  else if p₁ z = 4 then lo (p₂ z) 0
  else if p₁ z = 5 then lo (p₁ (p₂ z)) (p₂ (p₂ z)+1)
  else if p₁ z = 6 then hi (p₁ (p₂ z)) (p₂ (p₂ z)+1)
  else z

noncomputable def right (a b k : M) (P : M → M → Prop) (n z : M) : M :=
  if z = start then (if ready a b k n then fork 0 else if k = 0 then full else dead)
  else if ceil a b (n+1) = ceil a b n then dead
  else if p₁ z = 3 then fork (p₂ z)
  else if p₁ z = 4 then hi (p₂ z) 0
  else if p₁ z = 5 then (if seen P (p₁ (p₂ z)) (p₂ (p₂ z)) then dead else full)
  else if p₁ z = 6 then (if seen P (p₁ (p₂ z)) (p₂ (p₂ z)) then full else dead)
  else z

theorem pair_inj {c d i j : M} : pair c i = pair d j ↔ c = d ∧ i = j := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg p₁ h, by simpa using congrArg p₂ h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

variable {P : M → M → Prop} {u : M → M}

structure Lab (a b k : M) (P : M → M → Prop) (u : M → M) : Prop where
  code : F u
  root : u 1 = start
  l : ∀ x, 0 < x → u (2*x) = left a b k (ht x) (u x)
  r : ∀ x, 0 < x → u (2*x+1) = right a b k P (ht x) (u x)

theorem labeling (a b k : M) (dp : D (fun z => P (p₁ z) (p₂ z))) :
    ∃ u : M → M, Lab a b k P u := by
  let step (x c : M) := if x = 1 then start else
    if x = 2*(x/2) then left a b k (ht (x/2)) (get c (x/2))
    else right a b k P (ht (x/2)) (get c (x/2))
  have dleft {g f : M → M} (hg : F g) (hf : F f) :
      F (fun x => left a b k (g x) (f x)) := by
    have dr : D (fun x => ready a b k (g x)) := by unfold ready; internal
    unfold left start spine hi lo
    internal
  have dright {g f : M → M} (hg : F g) (hf : F f) :
      F (fun x => right a b k P (g x) (f x)) := by
    have app {i j : M → M} (hi : F i) (hj : F j) : D (fun z => P (i z) (j z)) := by
      simpa only [p₁_pair,p₂_pair] using Model.c_mem dp (Model.c_pair hi hj)
    have obs : D (fun z => seen P (p₁ (p₂ (f z))) (p₂ (p₂ (f z)))) := by
      unfold seen
      apply c_ex_le (by internal)
      apply app (by internal) (by internal)
    have dr : D (fun x => ready a b k (g x)) := by unfold ready; internal
    unfold right fork hi full dead
    internal
  obtain ⟨v,dv,_,vs⟩ := recF (f := fun _ : M => (0 : M))
    (g := fun _ i c => put c i (step i c)) (by internal) (by
      apply Model.c_put (by internal) (by internal)
      unfold step
      apply Model.c_ite (by internal) (by internal)
      apply Model.c_ite (by internal)
      · apply dleft (by internal) (by internal)
      · apply dright (by internal) (by internal))
  let u (x : M) := step x (v 0 x)
  have du : F u := by
    unfold u step
    apply Model.c_ite (by internal) (by internal)
    apply Model.c_ite (by internal)
    · apply dleft (by internal) (by internal)
    · apply dright (by internal) (by internal)
  have stable (i j : M) : i < j → get (v 0 j) i = u i := by
    refine ind (P := fun z => i < z → get (v 0 z) i = u i) (by internal) ?_ ?_ j
    · exact fun h => ((not_lt_of_ge zero_le) h).elim
    intro n ih h
    rw [vs]
    rcases (lt_succ.mp h).eq_or_lt with rfl|lt
    · exact get_put _ _ _
    rw [get_put_ne _ _ _ lt.ne]
    exact ih lt
  refine ⟨u, du, by simp [u,step], ?_, ?_⟩
  · intro x hx
    have h1 : 1 < 2*x := (show (1:M) ≤ x by simpa using succ_le.mpr hx).trans_lt (before_left hx)
    have h2 : (2*x)/2 = x := half_eq (Or.inl rfl)
    change step _ _ = _
    simp only [step, ite_eq_right h1.ne', h2, ite_true, stable _ _ (before_left hx)]
  · intro x hx
    have h1 : 1 < 2*x+1 := (show (1:M) ≤ x by simpa using succ_le.mpr hx).trans_lt (before_right hx)
    have h2 : (2*x+1)/2 = x := half_eq (Or.inr rfl)
    have hn : 2*x+1 ≠ 2*x := (lt_succ.mpr le_rfl).ne'
    change step _ _ = _
    simp only [step, ite_eq_right h1.ne', h2, ite_eq_right hn, stable _ _ (before_right hx)]

end Positive_Trees.RCA.Reverse
