module

public import Positive_Trees.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Filter Topology Set

namespace Positive_Trees.Reservoir

def prefixMap (n : ℕ) (x : RealCode) : Fin n → Bool := fun i => x i

private theorem prefix_closed (n : ℕ) (V : Set (Fin n → Bool)) :
    IsClosed (prefixMap n ⁻¹' V) := by
  have hc : Continuous (prefixMap n) := continuous_pi fun i => continuous_apply (i : ℕ)
  exact (isClosed_discrete V).preimage hc

def envelope (D : Set RealCode) (n : ℕ) : Set RealCode :=
  prefixMap n ⁻¹' (prefixMap n '' D)

theorem subset_envelope (D : Set RealCode) (n : ℕ) : D ⊆ envelope D n :=
  fun x hx => ⟨x, hx, rfl⟩

private theorem envelope_anti (D : Set RealCode) : Antitone (envelope D) := by
  intro n m hnm x hx
  obtain ⟨y, hy, he⟩ := hx
  exact ⟨y, hy, funext fun i => congrFun he ⟨i, i.isLt.trans_le hnm⟩⟩

private theorem iInter_envelope {D : Set RealCode} (hD : IsCompact D) :
    ⋂ n, envelope D n = D := by
  refine Subset.antisymm ?_ (subset_iInter (subset_envelope D))
  intro x hx
  have h : ∀ n, ∃ y ∈ D, prefixMap n y = prefixMap n x := mem_iInter.mp hx
  choose y hy he using h
  refine hD.isClosed.mem_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall hy)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (congrFun (he n) ⟨i, hn⟩).symm

variable {I : Type*} (μ : Measure RealCode) [IsProbabilityMeasure μ]
    (U : Ultrafilter I) (K : I → Set RealCode)

private theorem continuous_from_above {S : ℕ → Set RealCode}
    (h : ∀ n, IsClosed (S n)) (hm : Antitone S) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real (⋂ n, S n))) := by
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (h n).measurableSet.nullMeasurableSet)
      hm ⟨0, measure_ne_top μ _⟩)

/-- For compact D, its level covers have measures tending to the measure of D. -/
theorem envelope_limit {D : Set RealCode} (hD : IsCompact D) :
    Tendsto (fun n => μ.real (envelope D n)) atTop (𝓝 (μ.real D)) := by
  have ht := continuous_from_above μ (S := envelope D)
    (fun n => prefix_closed n _) (envelope_anti D)
  rwa [iInter_envelope hD] at ht

private noncomputable def excess (a : ℝ) (i : I) (S : Set RealCode) : ℝ :=
  μ.real (K i ∩ S) - a / 2 * μ.real S

private theorem excess_split (a : ℝ) (i : I) (S V : Set RealCode)
    (hv : MeasurableSet V) :
    excess μ K a i (S \ V) + excess μ K a i (S ∩ V) = excess μ K a i S := by
  unfold excess
  rw [show K i ∩ (S \ V) = (K i ∩ S) \ V by ext; simp [and_assoc],
    ← inter_assoc, sub_add_sub_comm, ← mul_add,
    measureReal_sdiff_add_inter hv, measureReal_sdiff_add_inter hv]

private theorem best_slice (a : ℝ) (n : ℕ) (S : Set RealCode) :
    ∃ R ⊆ S, (IsCompact S → IsCompact R) ∧
      ∀ᶠ i in U, excess μ K a i S ≤ excess μ K a i R ∧
        ∀ V : Set (Fin n → Bool), 0 ≤ excess μ K a i (R ∩ (prefixMap n ⁻¹' V)) := by
  classical
  let f (V : Set (Fin n → Bool)) (i : I) := excess μ K a i (S ∩ (prefixMap n ⁻¹' V))
  have h : ∀ᶠ i in U, ∃ V, ∀ W, f W i ≤ f V i := by
    apply Eventually.of_forall
    intro i
    obtain ⟨V, _, hV⟩ := Finset.univ.exists_max_image (fun W => f W i) Finset.univ_nonempty
    exact ⟨V, fun W => hV W (Finset.mem_univ W)⟩
  obtain ⟨V, hV⟩ := Ultrafilter.eventually_exists_iff.mp h
  refine ⟨S ∩ (prefixMap n ⁻¹' V), inter_subset_left,
    fun hS => hS.inter_right (prefix_closed n V), ?_⟩
  filter_upwards [hV] with i hi
  refine ⟨by simpa only [f, preimage_univ, inter_univ] using hi univ, ?_⟩
  intro W
  have hdiff : (S ∩ prefixMap n ⁻¹' V) \ (prefixMap n ⁻¹' W) = S ∩ prefixMap n ⁻¹' (V \ W) := by
    ext
    simp [and_assoc]
  have hsplit := excess_split μ K a i (S ∩ (prefixMap n ⁻¹' V)) _
    (prefix_closed n W).measurableSet
  rw [hdiff] at hsplit
  have hle := hi (V \ W)
  unfold f at hle
  linarith only [hsplit, hle]

private theorem transfer_slice {a : ℝ} (ha : 0 < a) (i : I)
    {D E : Set RealCode} (hd : IsCompact D) (hde : D ⊆ E)
    (hnear : μ.real E < μ.real D + a / 4 * μ.real D)
    (hex : 0 ≤ excess μ K a i E) :
    a / 4 * μ.real D ≤ μ.real (K i ∩ D) := by
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := K i ∩ E) hd.isClosed.measurableSet
  rw [inter_assoc, inter_eq_self_of_subset_right hde] at hsplit
  have hsd : μ.real ((K i ∩ E) \ D) ≤ μ.real (E \ D) :=
    measureReal_mono (fun _ h => ⟨h.1.2, h.2⟩)
  rw [measureReal_sdiff hde hd.isClosed.measurableSet] at hsd
  have hm := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hde) ha.le
  unfold excess at hex
  linarith

private theorem refine_tests (F : ℕ → Set I) (hF : ∀ n, F n ∈ (U : Filter I)) :
    ∃ A : ℕ → Set I, Antitone A ∧ (∀ n, A n ∈ (U : Filter I)) ∧ ∀ n, A n ⊆ F n := by
  let A (n : ℕ) := ⋂ k ∈ Finset.range (n + 1), F k
  refine ⟨A, ?_, ?_, ?_⟩
  · intro m n hmn i hi
    exact mem_iInter₂.mpr fun k hk =>
      mem_iInter₂.mp hi k ((Finset.range_mono (Nat.succ_le_succ hmn)) hk)
  · intro n
    exact (biInter_mem (Finset.range (n + 1)).finite_toSet).mpr fun k _ => hF k
  · intro n i hi
    exact mem_iInter₂.mp hi n (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- A common compact reservoir whose positive compact subsets all meet the original
family in proportion. Countably many nested tests suffice to certify the bounds. -/
theorem exists_core {B : Set RealCode} (hB : IsCompact B) (hsub : ∀ i, K i ⊆ B)
    {a : ℝ} (ha : 0 < a) (hmass : ∀ᶠ i in U, a ≤ μ.real (K i)) :
    ∃ C ⊆ B, IsCompact C ∧ a / 2 ≤ μ.real C ∧
      ∃ A : ℕ → Set I, Antitone A ∧ (∀ n, A n ∈ (U : Filter I)) ∧
        ∀ D ⊆ C, IsCompact D → ∃ n, ∀ i ∈ A n, a / 4 * μ.real D ≤ μ.real (K i ∩ D) := by
  choose slice hnext using best_slice μ U K a
  let S (n : ℕ) : Set RealCode := Nat.rec B (fun n R => slice n R) n
  have haS : Antitone S := antitone_nat_of_succ_le fun n => (hnext n (S n)).1
  have hcS : ∀ n, IsCompact (S n) := by
    intro n
    induction n with
    | zero => exact hB
    | succ n ih => exact (hnext n (S n)).2.1 ih
  have hex : ∀ n, ∀ᶠ i in U, a / 2 ≤ excess μ K a i (S n) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hmass] with i hi
      change a / 2 ≤ μ.real (K i ∩ B) - a / 2 * μ.real B
      rw [inter_eq_self_of_subset_left (hsub i)]
      have hb : μ.real B ≤ 1 := measureReal_le_one
      linarith [mul_le_mul_of_nonneg_left hb ha.le]
    | succ n ih =>
      filter_upwards [ih, (hnext n (S n)).2.2] with i hi hj
      exact hi.trans hj.1
  let C := ⋂ n, S n
  have hcs : ∀ n, C ⊆ S n := iInter_subset S
  have hC := hB.of_isClosed_subset (isClosed_iInter fun n => (hcS n).isClosed) (hcs 0)
  refine ⟨C, hcs 0, hC, ?_, ?_⟩
  · apply ge_of_tendsto (continuous_from_above μ (fun n => (hcS n).isClosed) haS)
    apply Eventually.of_forall
    intro n
    obtain ⟨i, hi⟩ := (hex n).exists
    have hle : μ.real (K i ∩ S n) ≤ μ.real (S n) := measureReal_mono inter_subset_right
    exact hi.trans ((sub_le_self _ (mul_nonneg (half_pos ha).le measureReal_nonneg)).trans hle)
  let F (n : ℕ) : Set I := {i | ∀ V : Set (Fin n → Bool),
    0 ≤ excess μ K a i (S (n+1) ∩ (prefixMap n ⁻¹' V))}
  have hF : ∀ n, F n ∈ (U : Filter I) := fun n =>
    ((hnext n (S n)).2.2).mono fun _ hi => hi.2
  obtain ⟨A, haA, hmA, hAF⟩ := refine_tests U F hF
  refine ⟨A, haA, hmA, ?_⟩
  intro D hd hD
  rcases measureReal_nonneg (μ := μ) (s := D) |>.eq_or_lt with hz | hp
  · exact ⟨0, fun i _ => by rw [← hz, mul_zero]; exact measureReal_nonneg⟩
  have ht := envelope_limit μ hD
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
    (lt_add_of_pos_right (μ.real D) (mul_pos (div_pos ha (by linarith : (0 : ℝ) < 4)) hp)))).exists
  refine ⟨n, fun i hi => transfer_slice μ K ha i hD
    (subset_inter (hd.trans (hcs (n+1))) (subset_envelope D n)) ?_ ?_⟩
  · exact (measureReal_mono inter_subset_right).trans_lt hn
  exact hAF n hi (prefixMap n '' D)

end Positive_Trees.Reservoir
