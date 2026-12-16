module

public import Positive_Trees.EndpointDegrees
public import Positive_Trees.JointCoding
public import Positive_Trees.SaturationComplexity

@[expose] public section

namespace Positive_Trees

open Fair Sharp MeasureTheory

private theorem block_saturated {r : ℕ} (hd : 2 ≤ 2^r) (j : ℕ)
    (hm : 1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (DNCFamily.codes r j)) x}) :
    saturated (2^r) (unpack (DNCFamily.codes r j)) ↔
      μ.real {x | Path (unpack (DNCFamily.codes r j)) x} = 1 - 1 / ((2^r : ℕ) : ℝ) := by
  refine ⟨measure_of_saturated hd hm, fun he => saturated_of_full hd he (n := r) ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := nonempty_of_measureReal_ne_zero hx.ne'
  have hb := DNCFamily.block_eq.mpr (seg_eq_iff.mp (mem_seg.mp hxy))
  rw [DNCFamily.path_iff, ← hb]
  exact (DNCFamily.path_iff r j y).mp hy

/-- Finite saturation alone, as a set of row indices, computes the halting problem. -/
theorem saturated_rows_compute_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    computes {tape (saturatedRows d c)} halting := by
  apply Separator.support_separator_computes_halting hd hc ht hm ps h
    (fun j => (saturatedRows_spec d c j).mpr)
  intro j hj
  rw [measure_of_saturated hd (hm j) ((saturatedRows_spec d c j).mp hj)]
  have : 0 < d := by omega
  exact (sub_lt_self _ (by positivity)).ne

/-- A single extractor suffices for each admissible pair of Turing degrees. -/
theorem realize_joint_degrees {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {P B : RealCode} (hP : IsPi02 P) (hB : IsPi02 B)
    (hk : computes {tape P} halting) (hi : computes {tape (fun i => P i && !(B i))} halting) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) P ∧
      SameDegree (saturatedRows d c) (fun i => P i && !(B i)) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | zero => simp at hd
  | succ r =>
    obtain ⟨b, hb, ht, hm, hE, hI⟩ := code_joint_rows r hP hB
    obtain ⟨c, hc, ht', hm', he, ho⟩ := interleave_blocks (r+1) hb ht hm
    refine ⟨c, hc, ht', hm', Separator.join_degree ?_ ?_, Separator.join_degree ?_ ?_,
      even_extractor (r+1) he⟩
    · apply Separator.compute_even (r := r+1) hk
      intro j
      rw [endpointRows_spec _ c (2*j), he, block_measure]
    · intro j
      apply Bool.eq_iff_iff.mpr
      rw [endpointRows_spec _ c _, ho, hE]
    · apply Separator.compute_even (r := r+1) hi
      intro j
      have h := hm' (2*j)
      rw [he] at h
      rw [saturatedRows_spec _ c (2*j), he, block_saturated hd j h, block_measure]
    · intro j
      apply Bool.eq_iff_iff.mpr
      rw [saturatedRows_spec _ c _, ho, hI]
      simp

/-- Joint classification of the exact-measure and finitely saturated index sets. -/
theorem joint_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (A D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) A ∧ SameDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ P B : RealCode, IsPi02 P ∧ IsPi02 B ∧ computes {tape P} halting ∧
      computes {tape (fun i => P i && !(B i))} halting ∧ SameDegree P A ∧
      SameDegree (fun i => P i && !(B i)) D := by
  constructor
  · rintro ⟨c, hc, ht, hm, hA, hD, ps, h⟩
    obtain ⟨B, hB, he⟩ := saturated_rows_diff_pi02 hd hc ht hm
    refine ⟨endpointRows d c, B, endpoint_rows_pi02 hd hc ht hm, hB,
      Separator.endpoint_computes_halting hd hc ht hm ps h, ?_, hA, ?_⟩
    · rw [← he]
      exact saturated_rows_compute_halting hd hc ht hm ps h
    · rwa [← he]
  · rintro ⟨P, B, hP, hB, hk, hi, hA, hD⟩
    obtain ⟨c, hc, ht, hm, he, hs, p, h⟩ := realize_joint_degrees hd hp hP hB hk hi
    exact ⟨c, hc, ht, hm, degree_trans he hA, degree_trans hs hD,
      [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

end Positive_Trees
