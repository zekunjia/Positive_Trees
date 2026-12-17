module

public import Positive_Trees.RCADensityBlock
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

variable {M : Type} [Model M] {P : M → M → Prop} {t u e i x H c d : M}

/-- Use only the first witness, so each requirement charges the tree once. -/
def First (P : M → M → Prop) (e t : M) : Prop :=
  P e t ∧ ∀ u < t, ¬ P e u

theorem first_unique (a : First P e t) (b : First P e u) : t = u :=
  le_antisymm (le_of_not_gt fun lt => a.2 _ lt b.1)
    (le_of_not_gt fun lt => b.2 _ lt a.1)

theorem first_exists (dp : D (fun z => P (p₁ z) (p₂ z))) (h : ∃ t, P e t) :
    ∃ t, First P e t := by
  obtain ⟨f,_,ok,least⟩ := leastF (P := fun _ => P e)
    (rel_code dp (by internal) (by internal)) (fun _ => h)
  exact ⟨f 0, ok 0, fun u hu h' => hu.not_ge (least 0 u h')⟩

/-- Place a block starting at an even position to keep the same perfect subtree. -/
def Allowed (P : M → M → Prop) (x e : M) : Prop :=
  ∀ t < ht x, First P e t → 2*t + (e+3) ≤ ht x → ¬ Blank (2*t) (2*t + (e+3)) x

def Slice (P : M → M → Prop) (i x : M) : Prop :=
  0 < x ∧ ∀ e < i, Allowed P x e

def Coding (P : M → M → Prop) (x : M) : Prop :=
  Slice P (ht x) x

theorem slice_code (dp : D (fun z => P (p₁ z) (p₂ z))) :
    D (fun z => Slice P (p₁ z) (p₂ z)) := by
  have obs {f g : M → M} (df : F f) (dg : F g) : D (fun z => First P (f z) (g z)) := by
    apply Model.c_and (rel_code dp df dg)
    apply Model.c_all dg
    apply Model.c_not
    exact rel_code dp (by internal) (by internal)
  unfold Slice Allowed
  apply Model.c_and (by internal)
  apply Model.c_all (by internal)
  apply Model.c_all (by internal)
  apply Model.c_imp (obs (by internal) (by internal))
  unfold Blank OneBit
  internal

theorem coding_code (dp : D (fun z => P (p₁ z) (p₂ z))) : D (Coding P) :=
  rel_code (slice_code dp) (Model.c_ht Model.c_id) Model.c_id

theorem allowed_parent (hx : 0 < x) (hd : d ≤ 1) (h : Allowed P (2*x+d) e) :
    Allowed P x e := by
  intro t lt first le z
  have step : ht (2*x+d) = ht x + 1 := by
    rcases hd.eq_or_lt with eq|lt'
    · rw [eq,ht_right hx]
    have eq : d = 0 := le_antisymm (lt_succ.mp (by simpa using lt')) zero_le
    rw [eq,add_zero,ht_left hx]
  exact h t (by rw [step]; exact lt_succ.mpr lt.le) first
    (by rw [step]; exact le.trans le_self_add)
    ((blank_child hx hd).mpr ⟨z, fun _ h' => (h'.not_ge le).elim⟩)

theorem slice_tree (P : M → M → Prop) (i : M) : Tree (Slice P i) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x (l|r) hx
  · exact ⟨hx, fun e lt => allowed_parent hx zero_le_one (by simpa using l.2 e lt)⟩
  exact ⟨hx, fun e lt => allowed_parent hx le_rfl (r.2 e lt)⟩

theorem coding_tree (P : M → M → Prop) : Tree (Coding P) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x (l|r) hx
  · refine ⟨hx, fun e lt => allowed_parent hx zero_le_one ?_⟩
    rw [add_zero]
    exact l.2 e (by rw [ht_left hx]; exact lt_succ.mpr lt.le)
  exact ⟨hx, fun e lt => allowed_parent hx le_rfl
    (r.2 e (by rw [ht_right hx]; exact lt_succ.mpr lt.le))⟩

theorem starts (e t : M) : 2*t < 2*t + (e+3) :=
  lt_add_of_pos_right _ ((show (0 : M) < 3 by norm_num).trans_le le_add_self)

theorem coding_even (P : M → M → Prop) (x : M) (h : EvenOnes x) : Coding P x := by
  refine ⟨h.1, ?_⟩
  intro e _ t lt _ le z
  have ht := (starts e t).trans_le le
  exact z _ ht le_rfl (starts e t) (h.2 t lt ht)

theorem coding_miss (a : First P e t) (hx : At (2*t + (e+3)) x)
    (z : Blank (2*t) (2*t + (e+3)) x) : ¬ Coding P x := by
  intro h
  have lt : e < ht x := by
    rw [hx.eq]
    exact (lt_add_of_pos_right _ (show (0 : M) < 3 by norm_num)).trans_le le_add_self
  have le : t ≤ 2*t := by rw [two_mul]; exact le_self_add
  exact h.2 e lt t (le.trans_lt ((starts e t).trans_eq hx.eq.symm)) a hx.eq.ge z

theorem slice_loss (ct : Counts (Slice P i) H c) (cr : Counts (Slice P (i+1)) H d) :
    E (i+3) * get c 1 ≤ E (i+3) * get d 1 + E H := by
  by_cases event : ∃ t, First P i t ∧ 2*t + (i+3) ≤ H
  · obtain ⟨t,ht,le⟩ := event
    have sub (x) (_hx : At H x) (a : Slice P i x) (b : ¬ Slice P (i+1) x) :
        Blank (2*t) (2*t + (i+3)) x := by
      by_contra no
      apply b
      refine ⟨a.1, ?_⟩
      intro e he
      rcases (lt_succ.mp he).eq_or_lt with eq|lt
      · subst e
        intro u _ hu _
        rwa [first_unique hu ht]
      exact a.2 e lt
    simpa using loss le ct cr sub
  have sub (x) (hx : At H x) : get c x ≤ get d x := by
    by_cases a : Slice P i x
    · have b : Slice P (i+1) x := by
        refine ⟨a.1, ?_⟩
        intro e he
        rcases (lt_succ.mp he).eq_or_lt with eq|lt
        · subst e
          exact fun t _ ht le => (event ⟨t,ht,le.trans_eq hx.eq⟩).elim
        exact a.2 e lt
      rw [ct.tip _ hx.pos hx.eq a,cr.tip _ hx.pos hx.eq b]
    rw [ct.off _ hx.pos hx.eq.le a]
    exact zero_le
  exact (mul_le_mul_of_nonneg_left ((Mass.count ct le_rfl).compare
    (Mass.count cr le_rfl) sub zero_le at_one) zero_le).trans le_self_add

end Positive_Trees.RCA.Density
