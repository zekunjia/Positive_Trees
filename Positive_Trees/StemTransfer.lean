module

public import Positive_Trees.TransferMeasure
public import Positive_Trees.StemOpen
public import Positive_Trees.StemProgram
public import Positive_Trees.MixtureStem
public import Positive_Trees.Cutoff
public import Positive_Trees.EffectiveTransfer

/-! A forced safety condition gives an enumeration relative to the old oracles and the
fixed paths. Each omitted set can be avoided on a uniformly large compact restriction. -/

@[expose] public section

open MeasureTheory Set Topology

namespace Positive_Trees.Packet.Program

open Fair

variable {O : Tapes} {S : Tree} {d : ℕ} {p : Stem} {σ : Word}
  {e : Program O} {f : Program (withStem O p.stem)}

/-- A witness with tail rows in the support can be approximated by a stem
extension. Realizing the safety assertion there certifies the reported trace. -/
private theorem safe_transfer
    (ha : ∀ G V, f.canonical G V ↔ e.canonical (attachRows p.stem G) V)
    (hf : Stem.frame.Ensures p (fun G => safe (e.canonical G) S))
    (hm : μ.real (cylinder σ) * (7/8) < μ.real (p.pool ∩ cylinder σ)) :
    safe (f.transfer σ) S := by
  obtain ⟨T, ht, -, hpos⟩ := Fair.exists_large
    (p.compact.inter_right (cylinder_clopen σ).isClosed) inter_subset_right hm
  intro a hu h
  obtain ⟨g, hg, hc⟩ := h T ht
  have fits : Fits p.stem (lifted σ T) (attachRows p.stem g) :=
    attachRows_iff.mpr ⟨g, hg, rfl⟩
  have hs : ∀ i ≥ p.stem.length, ∀ U ∈ 𝓝 (row (attachRows p.stem g) i),
      0 < μ.real (p.pool ∩ U) := by
    intro i hi U hU
    exact (hpos _ (fits.2 i hi) U hU).trans_le
      (measureReal_mono (Set.inter_subset_inter_left U inter_subset_left))
  obtain ⟨q, hq, hforce⟩ := Stem.open_refinement (p := p) (e.canonical_open (region a))
    ((ha g _).mp hc) fits.1 hs
  obtain ⟨G, hG, hsafe⟩ := (hf.mono hq).realize
  exact hsafe a hu (hforce G hG)

/-- Failure of transfer gives a single positive compact restriction on
which no completion can produce the report. -/
private theorem restrict_of_failure
    (ha : ∀ G V, f.canonical G V ↔ e.canonical (attachRows p.stem G) V)
    (hm : μ.real (cylinder σ) * (7/8) < μ.real (p.pool ∩ cylinder σ))
    {V : Set RealCode} (hv : ¬ f.transfer σ V) :
    ∃ K ∈ p.Eligible (μ.real (cylinder σ) * (5/8)),
      ∀ G, Fits p.stem K G → ¬ e.canonical G V := by
  unfold transfer at hv
  push Not at hv
  obtain ⟨T, ht, hT⟩ := hv
  let B := p.pool ∩ cylinder σ
  have hb : IsCompact B := p.compact.inter_right (cylinder_clopen σ).isClosed
  have hl := lifted_compact σ T
  have hmass : μ.real (cylinder σ) * (5/8) ≤ μ.real (B ∩ lifted σ T) := by
    have hle : μ.real (B ∪ lifted σ T) ≤ μ.real (cylinder σ) :=
      measureReal_mono (Set.union_subset inter_subset_right (lifted_subset σ T))
    have he := measureReal_union_add_inter (μ := μ) (s := B) hl.isClosed.measurableSet
    change μ.real (cylinder σ) * (7/8) < μ.real B at hm
    linarith only [he, hm, hle, lifted_mass σ ht]
  refine ⟨B ∩ lifted σ T, ⟨fun _ h => h.1.1, hb.inter_right hl.isClosed, hmass⟩, ?_⟩
  intro G hG h
  obtain ⟨g, hg, rfl⟩ := attachRows_iff.mp hG
  exact hT g (fun j => (hg j).2) ((ha g _).mpr h)

/-- Transfer a forced safety assertion to an enumerable family on the old
tapes and the finite stem. The same mass bound works for every omitted set. -/
theorem transfer_step (e : Program O) (p : Stem)
    (hr : RealTapes (withStem O p.stem)) (hi : invariant S d (withStem O p.stem))
    (hf : Stem.frame.Ensures p (fun G => safe (e.canonical G) S)) :
    ∃ a : ℝ, 0 < a ∧ ∃ E : Family, ¬ passes E d ∧
      ∀ V, ¬ E V → ∃ K ∈ p.Eligible a, ∀ G, Fits p.stem K G → ¬ e.canonical G V := by
  obtain ⟨σ, hσ⟩ := Fair.density p.compact.isClosed.measurableSet p.positive
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hm : μ.real (cylinder σ) * (7/8) < μ.real (p.pool ∩ cylinder σ) := by
    linarith only [hσ]
  have hp : 0 < μ.real (cylinder σ) := by
    rw [cylinder_mass]
    exact div_pos zero_lt_one (pow_pos zero_lt_two _)
  obtain ⟨f, ha⟩ := e.attach p.stem
  exact ⟨μ.real (cylinder σ) * (5/8), mul_pos hp (by norm_num), f.transfer σ,
    hi _ (transfer_upward f σ) (transfer_enumerable hr f σ) (safe_transfer ha hf hm),
    fun _ hv => restrict_of_failure ha hm hv⟩

end Positive_Trees.Packet.Program
