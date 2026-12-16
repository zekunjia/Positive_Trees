module

public import Positive_Trees.SeparatorOutputs

@[expose] public section

namespace Positive_Trees.BoundedUse

open MeasureTheory

private theorem free_count (W : RealCode) (m : ℕ) :
    ((Finset.range m).filter fun i => W i = true).card = ((seg W m).filter id).length := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    have he : seg W (m+1) = seg W m ++ [W m] := by
      unfold seg
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [he, Finset.range_add_one, Finset.filter_insert]
    cases h : W m <;> simp [ih, h]

/-- At depth n only the free input bits below the use can distinguish output cylinders. -/
theorem decoderRange_cover (L N : RealCode) (p : PrefixDecoder) (n : ℕ) :
    ∃ y : Fin (2 ^ ((seg (fun i => N i && !(L i)) (p.1.val n)).filter id).length) → RealCode,
      closure (decoderRange L N p) ⊆ ⋃ a, cylinder (seg (y a) n) := by
  classical
  let W : RealCode := fun i => N i && !(L i)
  let I := (Finset.range (p.1.val n)).filter fun i => W i = true
  let extend (a : I → Bool) : RealCode := fun i => if h : i ∈ I then a ⟨i,h⟩ else L i
  let out (a : I → Bool) := p.2.val (n, seg (extend a) (p.1.val n))
  let Y (a : I → Bool) := Classical.epsilon fun y : RealCode => seg y n ∈ out a
  let cell (a : I → Bool) := cylinder (seg (Y a) n)
  have cover : closure (decoderRange L N p) ⊆ ⋃ a, cell a := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun a => (Fair.cylinder_clopen _).isClosed)
    rintro y ⟨X, hl, hn, hy⟩
    let a : I → Bool := fun i => X i
    have eq : seg X (p.1.val n) = seg (extend a) (p.1.val n) := by
      refine seg_ext fun i hi => ?_
      dsimp only [extend]
      split
      · rfl
      · rename_i h
        refine Bool.eq_iff_iff.mpr ⟨fun hx => ?_, hl i⟩
        by_contra hL
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [W, hn i hx, hL]⟩)
    have hit : seg y n ∈ out a := by unfold out; rw [← eq]; exact hy n
    refine Set.mem_iUnion.mpr ⟨a, mem_seg.mpr ?_⟩
    have ex : ∃ z : RealCode, seg z n ∈ out a := ⟨y, hit⟩
    exact Part.mem_unique hit (Classical.epsilon_spec ex)
  have hc : Fintype.card (I → Bool) = 2 ^ ((seg W (p.1.val n)).filter id).length := by
    rw [← free_count W]
    simp [I]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨Y ∘ e.symm, cover.trans ?_⟩
  exact Set.iUnion_subset fun a => Set.subset_iUnion_of_subset (e a) (by simp [cell])

/-- The cover by output prefixes bounds the fair-coin measure of the closure. -/
theorem decoderRange_bound (L N : RealCode) (p : PrefixDecoder) (n : ℕ) :
    Fair.μ.real (closure (decoderRange L N p)) ≤
      (2 : ℝ) ^ ((seg (fun i => N i && !(L i)) (p.1.val n)).filter id).length / (2 : ℝ)^n := by
  obtain ⟨y,cover⟩ := decoderRange_cover L N p n
  apply (measureReal_mono cover).trans
  apply (measureReal_iUnion_fintype_le fun a => cylinder (seg (y a) n)).trans
  simp [Fair.cylinder_mass, div_eq_mul_inv]

end Positive_Trees.BoundedUse
