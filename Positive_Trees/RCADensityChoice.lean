module

public import Positive_Trees.RCADensityLower
public import Positive_Trees.RCADensityIndividual

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

section
variable {M : Type} [Arithmetic M]

/-- One good word at each accuracy 2^(-i-3). -/
def Selection (T : M → Prop) (f : M → M) : Prop :=
  ∀ i, Good T 1 (E (i+3)) (f i)

/-- Each row is a pair (length, table), listing only words and including
a good word. The existential gives nonemptiness, with no uniform length bound. -/
def Candidates (T : M → Prop) (g : M → M) : Prop :=
  ∀ i, (∀ j < p₁ (g i), 0 < get (p₂ (g i)) j) ∧
    ∃ j < p₁ (g i), Good T 1 (E (i+3)) (get (p₂ (g i)) j)

def Choice (S : Set (Set M)) (A : (M → Prop) → Prop) : Prop :=
  ∀ T, Coded S T → Tree T → A T → ∃ f, Graph S f ∧ Selection T f

def FiniteChoice (S : Set (Set M)) (A : (M → Prop) → Prop) : Prop :=
  ∀ T, Coded S T → Tree T → A T → ∃ g, Graph S g ∧ Candidates T g

end

variable {M : Type} [Model M] {P : M → M → Prop} {e t x : M}

theorem bound_witness (dp : D (fun z => P (p₁ z) (p₂ z))) (a : First P e t)
    (good : Good (Coding P) 1 (E (e+1+3)) x) : t < ht x := by
  by_contra! late
  let H := 2*t + (e+3)
  obtain ⟨c,ct⟩ := counts (coding_code dp) (coding_tree P) H
  have le : ht x ≤ 2*t := late.trans (by rw [two_mul]; exact le_self_add)
  have bad := excluded (le_refl H) ct (fun _ hx z => coding_miss a hx z)
    good.1 le le_self_add
  have eq : H - 2*t = e+3 := add_tsub_cancel_left _ _
  rw [eq] at bad
  have ok := good.2 H c (le.trans le_self_add) ct
  rw [add_right_comm e 1 3,E_succ,one_mul] at ok
  let q := E (e+3)
  let m := E (H - ht x)
  have impossible : 2*q*m < 2*q*m := calc
    _ ≤ 2*q * get c x + m := ok
    _ < 2*q * get c x + m + m := lt_add_of_pos_right _ (E_pos _)
    _ = 2 * (q * get c x + m) := by ring
    _ ≤ 2 * (q*m) := mul_le_mul_of_nonneg_left bad zero_le
    _ = _ := by ring
  exact lt_irrefl _ impossible

/-- Project using a bounded search in each list entry. There is no need
to know which candidate is good, or to compute a sequence of good indices. -/
theorem decode (dp : D (fun z => P (p₁ z) (p₂ z))) {g : M → M}
    (dg : F g) (cand : Candidates (Coding P) g) : D (fun e => ∃ t, P e t) := by
  have eq (e) : (∃ t, P e t) ↔
      ∃ j < p₁ (g (e+1)), ∃ t < ht (get (p₂ (g (e+1))) j), P e t := by
    constructor
    · intro h
      obtain ⟨t,a⟩ := first_exists dp h
      obtain ⟨j,hj,good⟩ := (cand (e+1)).2
      exact ⟨j,hj,t,bound_witness dp a good,a.1⟩
    rintro ⟨_,_,t,_,h⟩
    exact ⟨t,h⟩
  simp_rw [eq]
  apply Model.c_ex (by internal)
  apply Model.c_ex (by internal)
  exact rel_code dp (by internal) (by internal)

theorem singleton {T : M → Prop} {f : M → M} (df : F f) (ok : Selection T f) :
    ∃ g, F g ∧ Candidates T g := by
  refine ⟨fun i => pair 1 (put 0 0 (f i)), by internal, ?_⟩
  intro i
  simp only [p₁_pair,p₂_pair]
  refine ⟨?_,0,zero_lt_one, by rw [get_put]; exact ok i⟩
  intro j lt
  have eq : j = 0 := le_antisymm (lt_succ.mp (by simpa using lt)) zero_le
  rw [eq,get_put]
  exact (ok i).1

end Positive_Trees.RCA.Density
