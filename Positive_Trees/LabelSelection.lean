module

public import Positive_Trees.LabelStep

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Fixing one coordinate at a time restricts the available assignments for each request.
At exceptional coordinates the product of the remaining densities grows by at least a fixed factor,
so the bound on their number is independent of the size of the coordinate set. -/

@[expose] public section
namespace Positive_Trees.LabelSelection

variable {I B : Type} [Fintype B] {t : ℕ}

private def growth (t : ℕ) : ℚ := 1 + 1 / (t : ℚ)^2

private theorem growth_gt (ht : 2 ≤ t) : 1 < growth t := by
  have h : 0 < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  exact lt_add_of_pos_right _ (div_pos one_pos (pow_pos h _))

private theorem split (ht : 2 ≤ t) (x : I) (D : B → Finset (I → Fin t))
    (hp : ∀ i, (D i).Nonempty)
    (a : B → Fin (2*t)) :
    ∃ (f : B → Fin t) (u : ℚ),
      u * (∏ i, ((D i).card : ℚ)) ≤ (t : ℚ) ^ Fintype.card B *
        ∏ i, (((D i).filter (fun z => z x = f i)).card : ℚ) ∧
      (u = growth t ∨ u = 1 ∧ ∃ π : Fin t → Fin (2*t), Function.Injective π ∧
        ∀ i b, π b = a i → f i = b) := by
  let r (i : B) (b : Fin t) :=
    (t : ℚ) * ((D i).filter (fun z => z x = b)).card / (D i).card
  have pos (i : B) : 0 < ((D i).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hp i))
  have hr : ∀ i b, 0 ≤ r i b := fun i b =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pos i).le
  have hs (i : B) : ∑ b, r i b = (t : ℚ) := by
    have he : ∑ b, ((D i).filter (fun z => z x = b)).card = (D i).card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (D i) Finset.univ (fun z => z x)
    unfold r
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, he, mul_div_cancel_right₀ _ (pos i).ne']
  have aux (f : B → Fin t) (u : ℚ) (hu : u ≤ ∏ i, r i (f i)) :
      u * (∏ i, ((D i).card : ℚ)) ≤ (t : ℚ)^Fintype.card B *
        ∏ i, (((D i).filter (fun z => z x = f i)).card : ℚ) := by
    unfold r at hu
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ] at hu
    exact (le_div_iff₀ (Finset.prod_pos fun i _ => pos i)).mp hu
  rcases LabelStep.step ht a r hr hs with ⟨f,hf⟩ | ⟨f,π,hπ,hf,hg⟩
  · exact ⟨f,_,aux _ _ hf,Or.inl rfl⟩
  · exact ⟨f,_,aux _ _ hg,Or.inr ⟨rfl,π,hπ,hf⟩⟩

private theorem chooseLabels [DecidableEq I] (ht : 2 ≤ t)
    (a : I → B → Fin (2*t))
    (S : Finset I) (D : B → Finset (I → Fin t)) (hp : ∀ i, (D i).Nonempty)
    (hfix : ∀ i, ∀ z ∈ D i, ∀ w ∈ D i, ∀ x ∉ S, z x = w x) :
    ∃ (H : Finset I) (π : I → Fin t → Fin (2*t)) (z : B → I → Fin t),
      H ⊆ S ∧ (∀ i, z i ∈ D i) ∧ (∀ x, Function.Injective (π x)) ∧
      (∀ x ∈ S, x ∉ H → ∀ i b, π x b = a x i → z i x = b) ∧
      growth t ^ H.card * (∏ i, ((D i).card : ℚ)) ≤
        ((t : ℚ) ^ Fintype.card B) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty =>
    let e : Fin t → Fin (2*t) := Fin.castLE (by omega)
    refine ⟨∅, fun _ => e, fun i => (hp i).choose, le_rfl, fun i => (hp i).choose_spec,
      fun _ => Fin.castLE_injective _, by simp, ?_⟩
    have he (i : B) : (D i).card = 1 :=
      le_antisymm (Finset.card_le_one.mpr fun z hz w hw =>
        funext fun x => hfix i z hz w hw x (by simp)) (Finset.card_pos.mpr (hp i))
    simp [he]
  | @insert x S hx ih =>
    obtain ⟨f,u,hg,hu⟩ := split ht x D hp (a x)
    let E (i : B) := (D i).filter (fun z => z x = f i)
    let T := (t : ℚ)^Fintype.card B
    have hT : 0 < T := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hpos : 0 < u := by
      rcases hu with h|h
      · exact h.symm ▸ lt_trans zero_lt_one (growth_gt ht)
      · exact h.1.symm ▸ zero_lt_one
    have hprod : 0 < ∏ i, ((D i).card : ℚ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hp i))
    have hE : ∀ i, (E i).Nonempty := by
      have h : 0 < T * ∏ i, ((E i).card : ℚ) := (mul_pos hpos hprod).trans_le hg
      intro i
      by_contra hn
      have hz : ((E i).card : ℚ) = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hn]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero] at h
      exact lt_irrefl _ h
    have he : ∀ i, ∀ z ∈ E i, ∀ w ∈ E i, ∀ j ∉ S, z j = w j := by
      intro i z hz w hw j hj
      obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
      obtain ⟨hw,hw'⟩ := Finset.mem_filter.mp hw
      by_cases e : j = x
      · subst j; exact hz'.trans hw'.symm
      exact hfix i z hz w hw j (by simp [e,hj])
    obtain ⟨H,π,z,hs,hz,hi,hw,hb⟩ := ih E hE he
    have hz' (i : B) := Finset.mem_filter.mp (hz i)
    have hbound : growth t ^ H.card * u * (∏ i, ((D i).card : ℚ)) ≤
        T ^ (insert x S).card := by
      rw [Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left hg
        (pow_nonneg (zero_le_one.trans (growth_gt ht).le) _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hb hT.le
    rcases hu with rfl|⟨rfl,φ,hφ,hφ'⟩
    · refine ⟨insert x H,π,z,Finset.insert_subset_insert x hs,fun i => (hz' i).1,hi,?_,?_⟩
      · intro j hj hn
        simp only [Finset.mem_insert, not_or] at hn hj
        exact hw j (hj.resolve_left hn.1) hn.2
      · rw [Finset.card_insert_of_notMem (fun h => hx (hs h)), pow_succ]
        exact hbound
    · refine ⟨H,Function.update π x φ,z,hs.trans (Finset.subset_insert _ _),
        fun i => (hz' i).1,?_,?_,by simpa only [mul_one] using hbound⟩
      · intro j
        by_cases h : j = x <;> simp [h,hφ,hi]
      · intro j hj hn
        by_cases h : j = x
        · subst j
          rw [Function.update_self]
          exact fun i b eq => (hz' i).2.trans (hφ' i b eq)
        rw [Function.update_of_ne h]
        exact hw j ((Finset.mem_insert.mp hj).resolve_left h) hn

/-- For a dense set of assignments, a bounded number of exceptional coordinates
suffices to realize every request from a fixed finite family simultaneously. -/
theorem select (ht : 2 ≤ t) (B : Type) [Fintype B] {δ : ℚ} (hδ : 0 < δ) :
    ∃ s : ℕ, ∀ (I : Type) [Fintype I] (D : Finset (I → Fin t)),
      δ * (t : ℚ) ^ Fintype.card I ≤ D.card →
      ∀ a : I → B → Fin (2*t),
      ∃ (H : Finset I) (π : I → Fin t → Fin (2*t)) (z : B → I → Fin t),
        H.card ≤ s ∧ (∀ i, z i ∈ D) ∧ (∀ x, Function.Injective (π x)) ∧
        ∀ x ∉ H, ∀ i b, π x b = a x i → z i x = b := by
  classical
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (1 / δ^Fintype.card B) (growth_gt ht)
  refine ⟨s,?_⟩
  intro I _ D hD a
  have ht' : 0 < (t : ℚ) := Nat.cast_pos.mpr (by omega)
  have hD' : 0 < (D.card : ℚ) := lt_of_lt_of_le (mul_pos hδ (pow_pos ht' _)) hD
  obtain ⟨H,π,z,_,hm,hi,hw,hb⟩ := chooseLabels ht a Finset.univ (fun _ => D)
    (fun _ => Finset.card_pos.mp (Nat.cast_pos.mp hD')) (by simp)
  refine ⟨H,π,z,?_,hm,hi,fun x => hw x (Finset.mem_univ _)⟩
  rw [Finset.prod_const, Finset.card_univ, Finset.card_univ, pow_right_comm] at hb
  have he := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hδ (pow_pos ht' _)).le hD (Fintype.card B))
    (pow_nonneg (zero_le_one.trans (growth_gt ht).le) H.card)).trans hb
  rw [mul_pow, ← mul_assoc] at he
  have hk : growth t ^ H.card ≤ 1 / δ ^ Fintype.card B := by
    apply (le_div_iff₀ (pow_pos hδ _)).mpr
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using he)
      (pow_pos (pow_pos ht' (Fintype.card I)) (Fintype.card B))
  exact le_of_not_gt fun h => (not_lt_of_ge
    (pow_le_pow_right₀ (growth_gt ht).le h.le)) (hk.trans_lt hs)

end Positive_Trees.LabelSelection
