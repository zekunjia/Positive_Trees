module

public import Positive_Trees.RCAPreservation

public section

namespace Positive_Trees.RCA

namespace Paths

variable {M : Type} [Model M] {T : M → Prop}

private def Reach (T : M → Prop) (x n : M) : Prop :=
  ∃ y < (x+1)*E n, x*E n ≤ y ∧ T y

private def Live (T : M → Prop) (x : M) : Prop :=
  0 < x ∧ ∀ m, ∃ n, Reach T x (n+m)

private theorem live_root (tr : Tree T) (hi : Infinite T) : Live T 1 := by
  refine ⟨zero_lt_one, fun m => ?_⟩
  obtain ⟨x, hx, hm⟩ := hi m
  have pos := tr.1 x hx
  obtain ⟨hl, hu⟩ := (ht_iff pos).mp hm
  refine ⟨0, x, ?_, ?_, hx⟩
  · rwa [zero_add, one_add_one_eq_two, ← E_succ]
  · simpa using hl

private theorem live_mem (dt : D T) (tr : Tree T) {x : M} (hx : Live T x) : T x := by
  have back : ∀ n, Reach T x n → T x := by
    apply ind
    · unfold Reach; internal
    · rintro ⟨y, hy, hl, ht⟩
      rw [E_zero, mul_one] at hy hl
      exact (le_antisymm (lt_succ.mp hy) hl) ▸ ht
    intro n ih
    rintro ⟨y, hu, hl, hy⟩
    rw [E_succ, mul_left_comm] at hl hu
    have pos := mul_pos hx.1 (E_pos n)
    have lo : 1 ≤ x * E n := by simpa using succ_le.mpr pos
    have h2 : 1 < 2*(x*E n) := by
      apply one_lt_two.trans_le
      simpa using mul_le_mul_of_nonneg_left lo (zero_le : (0 : M) ≤ 2)
    obtain ⟨p,hp,child⟩ := child_cases (h2.trans_le hl)
    have ylo : 2*p ≤ y := by
      rcases child with rfl | rfl
      · exact le_rfl
      · exact le_self_add
    have yup : y < 2*(p+1) := by
      rw [mul_add, mul_one]
      rcases child with rfl | rfl
      · exact lt_add_of_pos_right _ zero_lt_two
      · exact add_lt_add_right one_lt_two _
    apply ih
    refine ⟨p, ?_, ?_, tr.2 p ?_ hp⟩
    · by_contra! h
      exact hu.not_ge ((mul_le_mul_of_nonneg_left h zero_le).trans ylo)
    · by_contra! h
      exact yup.not_ge ((mul_le_mul_of_nonneg_left (succ_le.mpr h) zero_le).trans hl)
    rcases child with rfl|rfl
    · exact Or.inl hy
    · exact Or.inr hy
  obtain ⟨n, hn⟩ := hx.2 0
  exact back _ hn

private theorem live_step {x : M} (hx : Live T x) :
    Live T (2*x) ∨ Live T (2*x+1) := by
  have pos := mul_pos zero_lt_two hx.1
  suffices (∀ m, ∃ n, Reach T (2*x) (n+m)) ∨ (∀ m, ∃ n, Reach T (2*x+1) (n+m)) from
    this.imp (fun h => ⟨pos,h⟩) (fun h => ⟨pos.trans_le le_self_add,h⟩)
  by_contra! bad
  obtain ⟨⟨a, ha⟩, b, hb⟩ := bad
  obtain ⟨n, y, hu, hl, ht⟩ := hx.2 (a+b+1)
  rw [← add_assoc, E_succ, ← mul_assoc, mul_comm _ (2 : M)] at hl hu
  by_cases h : y < (2*x+1)*E (n+(a+b))
  · apply ha (n+b)
    rw [add_assoc, add_comm b a]
    exact ⟨y, h, hl, ht⟩
  · apply hb (n+a)
    rw [add_assoc]
    rw [show 2*(x+1) = 2*x+1+1 by ring] at hu
    exact ⟨y, hu, le_of_not_gt h, ht⟩

end Paths

open Paths

/-- Arithmetical comprehension finds paths simultaneously in a coded family
of infinite binary trees. -/
theorem uniform_paths {M : Type} [Arithmetic M] {S : Set (Set M)}
    (r : ModelsRCA0 S) (h : Projection S) {T : M → M → Prop}
    (dt : Coded S (fun z => T (p₁ z) (p₂ z))) (tr : ∀ p, Tree (T p)) (hi : ∀ p, Infinite (T p)) :
    ∃ f : M → M → M, Graph S (fun z => f (p₁ z) (p₂ z)) ∧ ∀ p, Path (T p) (f p) := by
  classical
  let _ : Model M := r.model
  change D (fun z => T (p₁ z) (p₂ z)) at dt
  have mem {f g : M → M} (hf : F f) (hg : F g) : D (fun z => T (f z) (g z)) := by
    simpa only [p₁_pair, p₂_pair] using Model.c_mem dt (Model.c_pair hf hg)
  have dT (p : M) : D (T p) := mem (Model.c_const p) Model.c_id
  let R (z m n : M) := Reach (T (p₁ z)) (p₂ z) (n+m)
  have dR : D (fun z => R (p₁ (p₁ z)) (p₂ (p₁ z)) (p₂ z)) := by
    unfold R Reach
    apply Model.c_ex
    · internal
    apply Model.c_and
    · internal
    apply mem <;> internal
  have dEx : D (fun z => ∃ n, R (p₁ z) (p₂ z) n) :=
    h (fun z n => R (p₁ z) (p₂ z) n) dR
  have dAll : D (fun z => ∀ m, ∃ n, R z m n) := by
    have dn : D (fun z => ¬ ∃ m, ¬ ∃ n, R z m n) :=
      Model.c_not (h (fun z m => ¬ ∃ n, R z m n) (Model.c_not dEx))
    simpa only [not_exists, not_forall, not_not] using dn
  have dl : D (fun z => Live (T (p₁ z)) (p₂ z)) :=
    Model.c_and (by internal) dAll
  have lift {f g : M → M} (hf : F f) (hg : F g) : D (fun z => Live (T (f z)) (g z)) := by
    simpa only [p₁_pair, p₂_pair] using Model.c_mem dl (Model.c_pair hf hg)
  let next (p x : M) := if Live (T p) (2*x) then 2*x else 2*x+1
  obtain ⟨f, df, h0, hs⟩ := recF (f := fun _ => 1) (g := fun p _ x => next p x)
    (by internal) (by
      unfold next
      apply Model.c_ite
      · apply lift <;> internal
      · internal
      · internal)
  refine ⟨f, df, fun p => ⟨h0 p, ?_, ?_⟩⟩
  · have along : ∀ n, Live (T p) (f p n) := by
      apply ind
      · apply lift
        · internal
        · internal
      · rw [h0]; exact live_root (tr p) (hi p)
      intro n hn
      rw [hs]
      unfold next
      split
      · assumption
      · next hn' => exact (live_step hn).resolve_left hn'
    exact fun n => live_mem (dT p) (tr p) (along n)
  · intro n
    rw [hs]
    unfold next
    split <;> simp

end Positive_Trees.RCA
