module

public import Positive_Trees.BinaryChoice
public import Positive_Trees.SharpRestriction
public import Positive_Trees.SharpExample

@[expose] public section

namespace Positive_Trees

/-- No fixed finite list extracts a d-valued DNC function from all path tables
when every row has measure above 1 - 1/d. Equality is allowed if d is not
a power of two. No common margin above the threshold is required. -/
theorem no_finite_dnc_above_threshold {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) < Fair.μ.real {x | Path (unpack (c j)) x} ∨
      (1 - 1 / (d : ℝ) ≤ Fair.μ.real {x | Path (unpack (c j)) x} ∧ ¬ ∃ r : ℕ, d = 2^r))
    (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) ∧ ∀ p ∈ ps, ¬ComputesDNC d y p := by
  have h := Sharp.not_cover hd hc ht hm ps
  unfold Sharp.covers at h
  push Not at h
  exact h

/-- For binary output, strict majority in every row suffices to defeat
any finite list of oracle programs on one common path table. -/
theorem no_finite_binary_dnc_of_half_lt {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, (1 : ℝ) / 2 < Fair.μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) ∧ ∀ p ∈ ps, ¬ComputesBinaryDNC y p := by
  apply no_finite_dnc_above_threshold (d := 2) le_rfl hc ht _ ps
  intro j
  left
  norm_num
  linarith [hm j]

/-- Exact lower bounds on row measure consistent with a finite list
extracting a d-valued DNC function from every table of a computable family. -/
theorem dnc_extraction_threshold {d : ℕ} (hd : 2 ≤ d) (q : ℝ) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 0 < Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, q ≤ Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    q < 1 - 1 / (d : ℝ) ∨ (q = 1 - 1 / (d : ℝ) ∧ ∃ r : ℕ, d = 2^r) := by
  constructor
  · rintro ⟨c, hc, ht, _, hm, ps, h⟩
    by_contra hn
    apply Sharp.not_cover hd hc ht _ ps h
    intro j
    rcases lt_trichotomy q (1 - 1 / (d : ℝ)) with hlt | heq | hgt
    · exact (hn (Or.inl hlt)).elim
    · exact Or.inr ⟨heq ▸ hm j, fun hpow => hn (Or.inr ⟨heq, hpow⟩)⟩
    · exact Or.inl (hgt.trans_le (hm j))
  · intro h
    obtain ⟨c, hc, ht, hpos, hm, p, hp⟩ := dnc_extractor_family hd h
    exact ⟨c, hc, ht, hpos, hm, [p], fun y hy => ⟨p, by simp, hp y hy⟩⟩

end Positive_Trees
