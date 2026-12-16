module

public import Positive_Trees.IndividualLower
public import Positive_Trees.ArbitraryUpper

@[expose] public section

namespace Positive_Trees

/-- Exact common lower bounds allowing a finite covering list for arbitrary trees. -/
theorem arbitrary_extraction_threshold {d : ℕ} (hd : 2 ≤ d) (q : ℝ) :
    (∃ T : ℕ → Tree, (∀ j, Closed (T j)) ∧
      (∀ j, 0 < Fair.μ.real {x | Path (T j) x}) ∧
      (∀ j, q ≤ Fair.μ.real {x | Path (T j) x}) ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (T j) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    q < 1 - 1 / ((d : ℝ) + 1) ∨
      (q = 1 - 1 / ((d : ℝ) + 1) ∧ ∃ r : ℕ, d+1 = 2^r) := by
  constructor
  · rintro ⟨T, ht, _, hm, ps, h⟩
    by_contra hn
    obtain ⟨y, hy, hbad⟩ := no_finite_dnc_arbitrary hd ht (fun j => by
      rcases lt_trichotomy q (1 - 1 / ((d : ℝ) + 1)) with hlt | heq | hgt
      · exact (hn (Or.inl hlt)).elim
      · exact Or.inr ⟨heq ▸ hm j, fun hpow => hn (Or.inr ⟨heq, hpow⟩)⟩
      · exact Or.inl (hgt.trans_le (hm j))) ps
    obtain ⟨p, hp, hs⟩ := h y hy
    exact hbad p hp hs
  · intro h
    obtain ⟨c, _, ht, hpos, hm, p, hp⟩ := individual_extractor_family hd h
    exact ⟨fun j => unpack (c j), ht, hpos, hm, [p], fun y hy => ⟨p, by simp, hp y hy⟩⟩

/-- Requiring each tree to be computable individually leaves the threshold unchanged. -/
theorem individual_extraction_threshold {d : ℕ} (hd : 2 ≤ d) (q : ℝ) :
    (∃ c : ℕ → RealCode, (∀ j, Computable (c j)) ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 0 < Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, q ≤ Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    q < 1 - 1 / ((d : ℝ) + 1) ∨
      (q = 1 - 1 / ((d : ℝ) + 1) ∧ ∃ r : ℕ, d+1 = 2^r) := by
  constructor
  · rintro ⟨c, _, ht, hpos, hm, ps, h⟩
    exact (arbitrary_extraction_threshold hd q).mp ⟨fun j => unpack (c j), ht, hpos, hm, ps, h⟩
  · intro h
    obtain ⟨c, hc, ht, hpos, hm, p, hp⟩ := individual_extractor_family hd h
    exact ⟨c, hc, ht, hpos, hm, [p], fun y hy => ⟨p, by simp, hp y hy⟩⟩

/-- Below two thirds, one program suffices for a family of individually computable trees. -/
theorem individual_binary_extractor {q : ℝ} (hq : q < 2/3) :
    ∃ c : ℕ → RealCode, (∀ j, Computable (c j)) ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 0 < Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, q ≤ Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesBinaryDNC y p := by
  apply individual_extractor_family (d := 2) le_rfl
  left
  norm_num
  linarith

end Positive_Trees
