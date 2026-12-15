module

public import Mathlib.Algebra.BigOperators.Field

public import Positive_Trees.Stem
public import Positive_Trees.CommonSection

@[expose] public section
namespace Positive_Trees.Stem

open MeasureTheory CommonSection Fair

theorem overlap {B : Type} [Fintype B] [Nonempty B] (r : Stem)
    (K : B → Set RealCode) (hc : ∀ i, IsCompact (K i)) {a : ℝ} (ha : 0 < a)
    (hm : ∀ i, a * μ.real r.pool ≤ μ.real (K i ∩ r.pool)) :
    ∃ (I : Finset B) (D : Set RealCode), D ⊆ r.pool ∧ IsCompact D ∧
      a / 2 * Fintype.card B ≤ (I.card : ℝ) ∧
      a / 2 / 2 ^ Fintype.card B * μ.real r.pool ≤ μ.real D ∧ ∀ i ∈ I, D ⊆ K i := by
  let ν := μ.restrict r.pool
  let p := fun I => ν.real (pattern K ⁻¹' {I}) / μ.real r.pool
  have hk (i : B) := (hc i).measurableSet
  have hsum : ∑ I, p I = 1 := by
    unfold p
    rw [← Finset.sum_div, pattern_total ν K hk, measureReal_restrict_apply_univ,
      div_self r.positive.ne']
  have hp : a * Fintype.card B ≤ ∑ I, (I.card : ℝ) * p I := by
    unfold p
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← pattern_sum ν K hk, le_div_iff₀ r.positive]
    have hj (i : B) : a * μ.real r.pool ≤ ν.real (K i) := by
      rw [measureReal_restrict_apply (hk i)]
      exact hm i
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hj i
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
    exact (mul_right_comm _ _ _).le.trans (by rwa [mul_comm])
  obtain ⟨I,hi,hD⟩ := pattern_bound p
    (fun _ => div_nonneg measureReal_nonneg r.positive.le) hsum ha hp
  let D := {x | x ∈ r.pool ∧ ∀ i ∈ I, x ∈ K i}
  have sub : D ⊆ r.pool := fun _ hx => hx.1
  have hd : IsClosed D := by
    change IsClosed (r.pool ∩ {x | ∀ i ∈ I, x ∈ K i})
    apply r.compact.isClosed.inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => (hc i).isClosed
  refine ⟨I,D,sub,r.compact.of_isClosed_subset hd sub,hi,?_,fun i hi x hx => hx.2 i hi⟩
  have hb := (le_div_iff₀ r.positive).mp hD
  rw [measureReal_restrict_apply (measurable_pattern K hk I)] at hb
  apply hb.trans
  refine measureReal_mono ?_
  intro x hx
  have he : pattern K x = I := hx.1
  exact ⟨hx.2,fun i h => (mem_pattern K x i).mp (he.symm ▸ h)⟩

end Positive_Trees.Stem
