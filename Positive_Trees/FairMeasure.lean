module

public import Positive_Trees.Rank
public import Positive_Trees.Reservoir
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Positive_Trees.Fair

noncomputable section

/-- One unbiased bit. -/
def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin, ENNReal.inv_two_add_inv_two]

private theorem coin_value (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [coin]

/-- Independent fair bits on a finite set of positions. -/
abbrev marginal (I : Finset ℕ) : Measure (I → Bool) :=
  Measure.pi fun _ : I => coin

open Finset in
/-- Consistency of the finite product laws. The rectangle calculation is adapted
from Mathlib's `isProjectiveMeasureFamily_pi` (Etienne Marion, Apache 2.0). -/
theorem coherent {X : ℕ → Type} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProjectiveMeasureFamily (fun I : Finset ℕ => Measure.pi (fun i : I => ν i)) := by
  classical
  intro I J h
  refine Measure.pi_eq fun V hv => ?_
  simp_rw [Measure.map_apply (Finset.measurable_restrict₂ h) (.univ_pi hv),
    Finset.restrict₂_preimage h, Measure.pi_pi, prod_eq_prod_extend]
  refine (prod_subset_one_on_sdiff h (fun n hn => ?_) (fun n hn => ?_)).symm
  · rw [Function.extend_val_apply (Finset.mem_sdiff.mp hn).1,
      dite_eq_right (Finset.mem_sdiff.mp hn).2, measure_univ]
  · rw [Function.extend_val_apply hn, Function.extend_val_apply (h hn), dite_eq_left hn]

/-- The fair-coin probability on binary sequences. -/
def μ : Measure RealCode := projectiveLimit marginal (coherent (X := fun _ => Bool) fun _ => coin)

private theorem marginal_spec :
    IsProjectiveLimit (α := fun _ : ℕ => Bool) μ marginal :=
  isProjectiveLimit_projectiveLimit (coherent (X := fun _ => Bool) fun _ => coin)

instance : IsProbabilityMeasure μ := marginal_spec.isProbabilityMeasure

private theorem initial_bits (s : Word) :
    seg (fun i => s.getD i false) s.length = s := by
  apply List.ext_getElem
  · exact seg_length _ _
  · intro i hi hj
    simp [seg, List.getD]

private theorem cylinder_set (s : Word) :
    cylinder s = MeasureTheory.cylinder (α := fun _ : ℕ => Bool) (Finset.range s.length)
      {fun i : ↥(Finset.range s.length) => s.getD i false} := by
  ext x
  change seg x s.length = s ↔ (Finset.range s.length).restrict x = _
  conv_lhs => rhs; rw [← initial_bits s]
  simp only [seg_eq_iff, funext_iff, Finset.restrict_def, Subtype.forall,
    Finset.mem_range]

/-- Every finite cylinder is clopen in the product topology. -/
theorem cylinder_clopen (w : Word) : IsClopen (cylinder w) := by
  let π : RealCode → (↥(Finset.range w.length) → Bool) := (Finset.range w.length).restrict
  have hc : Continuous π := continuous_pi fun i => continuous_apply (i : ℕ)
  rw [cylinder_set]
  exact (isClopen_discrete _).preimage hc

/-- A cylinder of length n has probability 2⁻ⁿ. -/
theorem cylinder_mass (w : Word) : μ.real (cylinder w) = 1 / (2 : ℝ)^w.length := by
  rw [Measure.real, cylinder_set, marginal_spec.measure_cylinder _ (measurableSet_singleton _)]
  simp [marginal, Measure.pi_singleton, coin_value, one_div, inv_pow]

open Reservoir

private theorem ofFn_cylinder_iff {n : ℕ} (x : RealCode) (f : Fin n → Bool) :
    x ∈ cylinder (List.ofFn f) ↔ prefixMap n x = f := by
  simp only [cylinder, mem_ofPred_eq, List.length_ofFn, seg, List.ofFn_inj]
  rfl

private theorem envelope_bound (D Y : Set RealCode) (n : ℕ) {c : ℝ}
    (h : ∀ w : Word, w.length = n → μ.real (Y ∩ cylinder w) ≤ c * μ.real (cylinder w)) :
    μ.real (Y ∩ envelope D n) ≤ c * μ.real (envelope D n) := by
  classical
  let V := prefixMap n '' D
  let cell (u : V) := cylinder (List.ofFn u.val)
  have he : envelope D n = ⋃ u : V, cell u := by
    ext x
    change prefixMap n x ∈ V ↔ _
    simp only [mem_iUnion, cell, ofFn_cylinder_iff]
    exact ⟨fun hx => ⟨⟨_, hx⟩, rfl⟩, fun ⟨u, hu⟩ => hu.symm ▸ u.property⟩
  have hd : Pairwise (Function.onFun Disjoint cell) := by
    intro u v hne
    refine Set.disjoint_left.mpr fun x hu hv => ?_
    exact hne (Subtype.ext (((ofFn_cylinder_iff x u.val).mp hu).symm.trans
      ((ofFn_cylinder_iff x v.val).mp hv)))
  have hm : ∀ u, MeasurableSet (cell u) := fun u => (cylinder_clopen _).isClosed.measurableSet
  rw [he, inter_iUnion, measureReal_iUnion_fintype hd hm, Finset.mul_sum]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun u _ =>
    h (List.ofFn u.val) List.length_ofFn)

/-- Arbitrarily deep cylinders of relative density greater than 1−ε. -/
theorem density_above {Y : Set RealCode} (hY : MeasurableSet Y) (hp : 0 < μ.real Y)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ w : Word, N ≤ w.length ∧ (1-ε) * μ.real (cylinder w) < μ.real (Y ∩ cylinder w) := by
  have hpos : 0 < μ Y := pos_iff_ne_zero.mpr
    ((measureReal_ne_zero_iff (measure_ne_top μ Y)).mp hp.ne')
  obtain ⟨D, hd, hD, hpd⟩ := hY.exists_lt_isCompact hpos
  have hdpos : 0 < μ.real D := ENNReal.toReal_pos hpd.ne' (measure_ne_top μ D)
  by_contra! h
  have hlim := (envelope_limit μ hD).const_mul (1 - ε)
  have hb : μ.real D ≤ (1-ε) * μ.real D := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (measureReal_mono (subset_inter hd (subset_envelope D n))).trans
      (envelope_bound D Y n (fun w hw => h w (hn.trans_eq hw.symm)))
  linarith [mul_pos hε hdpos]

/-- Every positive measurable set admits a cylinder of relative density above 1−ε. -/
theorem density {Y : Set RealCode} (hY : MeasurableSet Y) (hp : 0 < μ.real Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w, (1-ε) * μ.real (cylinder w) < μ.real (Y ∩ cylinder w) := by
  obtain ⟨w, -, h⟩ := density_above hY hp hε 0
  exact ⟨w, h⟩

instance : NoAtoms μ := by
  apply NoAtoms.mk'
  intro s hs hp
  have hpr : 0 < μ.real s := ENNReal.toReal_pos hp.ne' (measure_ne_top μ s)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpr (show (1 : ℝ) / 2 < 1 by linarith)
  obtain ⟨w, hw, h⟩ := density_above hs hpr (show (0 : ℝ) < 1 by linarith) n
  rw [sub_self, zero_mul] at h
  refine ⟨s ∩ cylinder w, inter_subset_left, pos_iff_ne_zero.mpr
    ((measureReal_ne_zero_iff (measure_ne_top μ _)).mp h.ne'), ?_⟩
  apply lt_of_not_ge
  intro hle
  have hb : μ.real s ≤ μ.real (cylinder w) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (hle.trans (measure_mono inter_subset_right))
  rw [cylinder_mass, ← one_pow w.length (M := ℝ), ← div_pow] at hb
  exact hn.not_ge (hb.trans (pow_le_pow_of_le_one (by linarith) (by linarith) hw))

instance : NullSingletonClass μ where
  measure_singleton x := by
    by_contra hx
    obtain ⟨D, hd, -, hp, hlt⟩ := NoAtoms.exists_measurable_subset_lt
      (measurableSet_singleton x) (pos_iff_ne_zero.mpr hx)
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hp.ne'
    have he : y = x := hd hy
    exact hlt.not_ge (measure_mono (singleton_subset_iff.mpr (he ▸ hy)))

end

end Positive_Trees.Fair
