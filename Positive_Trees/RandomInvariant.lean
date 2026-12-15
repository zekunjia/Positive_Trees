module

public import Positive_Trees.CommonSection
public import Positive_Trees.BadFormula
public import Mathlib.MeasureTheory.Measure.Continuity

/-! If a program violated the invariant on a set of positive measure, a majority vote
on a suitable cylinder would give a violation using only the old oracles. -/

@[expose] public section

namespace Positive_Trees.RandomInvariant

open MeasureTheory Packet Forcing Set Filter Topology

theorem measurable_prefix (U : Word → Prop) (n : ℕ) :
    MeasurableSet {x : RealCode | U (seg x n)} := by
  let f : RealCode → (Fin n → Bool) := fun x i => x i
  have hf : Continuous f := continuous_pi fun i => continuous_apply (i : ℕ)
  exact ((isClosed_discrete {v : Fin n → Bool | U (List.ofFn v)}).preimage hf).measurableSet

theorem measurable_formula (φ : Formula) : MeasurableSet {x | φ.Holds x} := by
  induction φ with
  | atom U =>
    simp only [Formula.Holds, Set.ofPred_exists]
    exact MeasurableSet.iUnion (measurable_prefix U)
  | conj f ih =>
    simp only [Formula.Holds, Set.ofPred_forall]
    exact MeasurableSet.iInter ih
  | disj f ih =>
    simp only [Formula.Holds, Set.ofPred_exists]
    exact MeasurableSet.iUnion ih
  | neg φ ih => exact ih.compl

theorem measurable_definable {P : RealCode → Prop} (h : Definable P) :
    MeasurableSet {x | P x} := by
  obtain ⟨φ, hφ⟩ := h
  rw [show {x | P x} = {x | φ.Holds x} by ext x; exact (hφ x).symm]
  exact measurable_formula φ

variable (μ : Measure RealCode) [IsFiniteMeasure μ]

/-- A strict lower bound on the mass of an increasing union is already
attained by one stage. This permits a uniform cutoff before each deletion. -/
private theorem cutoff (Y : Set RealCode) (Z : ℕ → Set RealCode) (hz : Monotone Z)
    (hcov : Y ⊆ ⋃ n, Z n) {r : ℝ} (h : r < μ.real Y) :
    ∃ N, r < μ.real (Z N) := by
  have hl : r < μ.real (⋃ n, Z n) := lt_of_lt_of_le h (measureReal_mono hcov)
  have ht : Tendsto (fun n => μ.real (Z n)) atTop (𝓝 (μ.real (⋃ n, Z n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hz)
  exact (ht.eventually (lt_mem_nhds hl)).exists

variable {O : Tapes} (e : Program O) (P : Set RealCode)

def majority (V : Set RealCode) : Prop :=
  μ.real P / 2 < μ.real {x | x ∈ P ∧ Program.canonical e x V}

theorem majority_upward : upward (majority μ e P) := by
  intro U V hu hv hs h
  exact lt_of_lt_of_le h (measureReal_mono fun x hx =>
    ⟨hx.1, Program.canonical_upward e x U V hu hv hs hx.2⟩)

private theorem test_zero {Y H : Set RealCode} (hy : Y ⊆ P)
    (hlarge : 3 / 4 * μ.real P < μ.real Y) {t p q n : ℕ} (ht : 2 ≤ t) (hp : 0 < p)
    (hall : ∀ x ∈ Y, test (Program.canonical e x) H t p (8*q) n 0) :
    test (majority μ e P) H t p q n 0 := by
  classical
  intro C hc
  let K (z : Hit.Group n → Fin t) := {x | ¬Program.canonical e x (selection H C z)}
  let D := failure (majority μ e P) H n C
  have hk (z) : MeasurableSet (K z) :=
    measurable_definable (Program.canonical_definable e _).neg
  have hm (x) (hx : x ∈ Y) : 8*q * (CommonSection.pattern K x).card ≤ p * t^(2^n) := by
    have he : CommonSection.pattern K x = failure (Program.canonical e x) H n C := by
      ext z
      simp [Packet.failure, K]
    rw [he]
    exact (hall x hx C hc).le
  have hupper := CommonSection.multiplicity μ K hk hm
  have h₀ : 0 < μ.real P := by
    have := measureReal_mono (μ := μ) hy
    linarith
  have hlo (z) (hz : z ∈ D) : μ.real P / 4 ≤ μ.real (Y ∩ K z) := by
    have hnot : ¬majority μ e P (selection H C z) := (Finset.mem_filter.mp hz).2
    unfold majority at hnot
    have hsub : Y ⊆ (Y ∩ K z) ∪ {x | x ∈ P ∧ Program.canonical e x (selection H C z)} := by
      intro x hx
      by_cases h : Program.canonical e x (selection H C z)
      · exact .inr ⟨hy hx, h⟩
      · exact .inl ⟨hx, h⟩
    have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith
  have hl := (Finset.sum_le_sum hlo).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ => measureReal_nonneg))
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  have hsum := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (8*q))).trans
    (hupper.trans (mul_le_mul_of_nonneg_left (measureReal_mono hy) (Nat.cast_nonneg _)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hsum
  have hpos : (0 : ℝ) < ↑(p * t^(2^n)) * μ.real P :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hp (Nat.pow_pos (by omega)))) h₀
  have h : ((q * D.card : ℕ) : ℝ) < ↑(p * t^(2^n)) := by
    rw [Nat.cast_mul]
    apply lt_of_mul_lt_mul_right _ h₀.le
    linarith only [hsum, hpos]
  exact_mod_cast h

/-- Uniformize the current cutoff before the deletion is chosen. The strict
mass threshold survives each finite recursive step unchanged. -/
theorem transfer_test {Y H : Set RealCode} (hy : Y ⊆ P)
    (hlarge : 3 / 4 * μ.real P < μ.real Y) {t p q n d : ℕ} (ht : 2 ≤ t) (hp : 0 < p)
    (hall : ∀ x ∈ Y, test (Program.canonical e x) H t p (8*q) n d) :
    test (majority μ e P) H t p q n d := by
  induction d generalizing Y H with
  | zero => exact test_zero μ e P hy hlarge ht hp hall
  | succ d ih =>
    intro s
    let Z (N : ℕ) := {x | x ∈ Y ∧ ∀ L ≥ N, ∀ A : Finset (Hit.Group L), A.card ≤ s →
      test (Program.canonical e x) (Hit.remove H A) t p (8*q) n d}
    have mono : Monotone Z := by
      intro i j hij x hx
      exact ⟨hx.1, fun L hl => hx.2 L (hij.trans hl)⟩
    have cov : Y ⊆ ⋃ N, Z N := by
      intro x hx
      obtain ⟨N, hN⟩ := hall x hx s
      exact mem_iUnion.mpr ⟨N, hx, hN⟩
    obtain ⟨N, hN⟩ := cutoff μ Y Z mono cov hlarge
    exact ⟨N, fun L hl A ha =>
      ih (Y := Z N) (fun _ hx => hy hx.1) hN (fun _ hx => hx.2 L hl A ha)⟩

theorem transfer_passes {Y : Set RealCode} (hy : Y ⊆ P)
    (hlarge : 3 / 4 * μ.real P < μ.real Y) {d : ℕ}
    (hall : ∀ x ∈ Y, passes (Program.canonical e x) d) :
    passes (majority μ e P) d := by
  intro t ht p q hp hpq
  let Z (N : ℕ) := {x | x ∈ Y ∧ ∀ n ≥ N,
    test (Program.canonical e x) ∅ t p (8*q) n d}
  have mono : Monotone Z := by
    intro i j hij x hx
    exact ⟨hx.1, fun n hn => hx.2 n (hij.trans hn)⟩
  have cov : Y ⊆ ⋃ N, Z N := by
    intro x hx
    obtain ⟨N, hN⟩ := hall x hx t ht p (8*q) hp (by omega)
    exact mem_iUnion.mpr ⟨N, hx, hN⟩
  obtain ⟨N, hN⟩ := cutoff μ Y Z mono cov hlarge
  exact ⟨N, fun n hn => transfer_test μ e P (Y := Z N) (fun _ hx => hy hx.1)
    hN ht hp (fun _ hx => hx.2 n hn)⟩

theorem transfer_safe {Y : Set RealCode} (hy : Y ⊆ P)
    (hlarge : 3 / 4 * μ.real P < μ.real Y) {S : Tree}
    (hall : ∀ x ∈ Y, safe (Program.canonical e x) S) :
    safe (majority μ e P) S := by
  intro a ha hm
  have hu : MeasurableSet {x | Program.canonical e x (region a)} :=
    measurable_definable (Program.canonical_definable e _)
  let V := {x | Program.canonical e x (region a)}
  have he := measureReal_sdiff_add_inter (μ := μ) (s := P) hu
  unfold majority at hm
  change μ.real P / 2 < μ.real (P ∩ V) at hm
  change μ.real (P \ V) + μ.real (P ∩ V) = μ.real P at he
  have hl : μ.real (P \ V) < μ.real Y := by linarith [measureReal_nonneg (μ := μ) (s := P)]
  by_contra h
  apply hl.not_ge
  refine measureReal_mono ?_
  exact fun x hx => ⟨hy hx, fun hv => h (hall x hx a ha hv)⟩

def witnesses (S : Tree) (d : ℕ) : Set RealCode :=
  {x | safe (Program.canonical e x) S ∧ passes (Program.canonical e x) d}

theorem measurable_witnesses (S : Tree) (d : ℕ) : MeasurableSet (witnesses e S d) := by
  have hsafe : Definable (fun x => safe (Program.canonical e x) S) := by
    unfold safe
    apply Definable.all
    intro a
    exact (Definable.const _).imp ((Program.canonical_definable e _).imp (.const _))
  exact measurable_definable
    (hsafe.and (definable_passes (Program.canonical_definable e) d))

variable {S : Tree} {d : ℕ}

theorem witnesses_null (hi : invariant S d O)
    (hd : ∀ A : Set RealCode, MeasurableSet A → 0 < μ.real A →
      ∃ w, 7 / 8 * μ.real (cylinder w) < μ.real (cylinder w ∩ A))
    (hen : ∀ w : Word, enumerable O (majority μ e (cylinder w))) :
    μ (witnesses e S d) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  by_contra hn
  obtain ⟨w, hw⟩ := hd _ (measurable_witnesses e S d)
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  let Y := cylinder w ∩ witnesses e S d
  have hsub : Y ⊆ cylinder w := inter_subset_left
  have hlarge : 3 / 4 * μ.real (cylinder w) < μ.real Y := by
    unfold Y
    linarith [measureReal_nonneg (μ := μ) (s := cylinder w)]
  exact hi _ (majority_upward μ e _) (hen w)
    (transfer_safe μ e _ hsub hlarge (fun _ h => h.2.1))
    (transfer_passes μ e _ hsub hlarge (fun _ h => h.2.2))

/-- Almost-everywhere preservation for one additional real. The two
measure-specific inputs are prefix density and effective enumeration of
the strict majority events in each cylinder. -/
theorem preserve (ho : O.Countable) (hi : invariant S d O)
    (hd : ∀ A : Set RealCode, MeasurableSet A → 0 < μ.real A →
      ∃ w, 7 / 8 * μ.real (cylinder w) < μ.real (cylinder w ∩ A))
    (hen : ∀ (e : Program O) (w : Word), enumerable O (majority μ e (cylinder w))) :
    ∀ᵐ x ∂μ, invariant S d (insert (tape x) O) := by
  obtain ⟨list, surj⟩ := Program.listing ho
  have h : ∀ᵐ x ∂μ, ∀ n, x ∉ witnesses (list n) S d := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    simpa using witnesses_null μ (list n) hi hd (hen _)
  filter_upwards [h] with x hx
  rintro E hup ⟨f, hf, hv⟩ hs hp
  obtain ⟨e, rfl⟩ := Program.complete hf
  obtain ⟨n, rfl⟩ := surj e
  have hver : Program.verifies (list n) x E := hv
  have agree (V : Set RealCode) (hc : Hit.Clopen V) :=
    Program.canonical_iff hver hup hc
  apply hx n
  exact ⟨fun a hu ha => hs a hu ((agree _ (region_clopen _)).mp ha),
    (Program.passes_congr agree d).mpr hp⟩

end Positive_Trees.RandomInvariant
