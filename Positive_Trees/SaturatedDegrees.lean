module

public import Positive_Trees.JointDegrees
public import Positive_Trees.DegreePadding

public section

namespace Positive_Trees

open Fair

/-- At a dyadic threshold the possible degrees of the saturated rows are
the degrees of differences of two Π⁰₂ sets whose difference computes the halting set. -/
theorem saturated_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ P B : RealCode, IsPi02 P ∧ IsPi02 B ∧
      computes {tape (fun i => P i && !(B i))} halting ∧
      SameDegree (fun i => P i && !(B i)) D := by
  constructor
  · rintro ⟨c, hc, ht, hm, hs, ps, h⟩
    obtain ⟨B, hb, he⟩ := saturated_rows_diff_pi02 hd hc ht hm
    refine ⟨endpointRows d c, B, endpoint_rows_pi02 hd hc ht hm, hb, ?_⟩
    rw [← he]
    exact ⟨saturated_rows_compute_halting hd hc ht hm ps h, hs⟩
  · rintro ⟨P, B, hP, hB, hk, hs⟩
    obtain ⟨P', B', hP', hB', hu, hv, _⟩ := pad_difference hP hB
    have hk' : computes {tape (fun i => P' i && !(B' i))} halting := by
      apply Nat.RecursiveIn.subst hk
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact hv.1
    obtain ⟨c, hc, ht, hm, _, hi, p, h⟩ := realize_joint_degrees hd hp hP' hB' hu hk'
    exact ⟨c, hc, ht, hm, degree_trans hi (degree_trans hv hs),
      [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

/-- One extractor can coexist with exact-measure indices of degree 0′
and finitely saturated indices of strictly higher degree 0″. -/
theorem exact_first_saturated_second {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) halting ∧
      SameDegree (saturatedRows d c) (oracleJump halting) ∧
      ¬computes {tape (endpointRows d c)} (saturatedRows d c) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  have ht : IsPi02 (fun _ => true) :=
    ⟨fun _ _ _ => true, .const true, by simp⟩
  obtain ⟨P, B, hP, hB, hk, hi, he⟩ := pad_difference ht jump_complement_pi02
  have hu : SameDegree (fun i => P i && !(B i)) (oracleJump halting) := by
    simpa using hi
  have hv := he (show computes {tape halting} (fun _ => true) from Total.const 1)
  have hs : computes {tape (fun i => P i && !(B i))} halting := by
    apply Nat.RecursiveIn.subst (jump_computes halting)
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact hu.1
  obtain ⟨c, hc, htc, hm, ha, hb, hex⟩ := realize_joint_degrees hd hp hP hB hk hs
  have h₁ := degree_trans ha hv
  have h₂ := degree_trans hb hu
  refine ⟨c, hc, htc, hm, h₁, h₂, ?_, hex⟩
  intro h
  apply not_computes_jump halting
  apply Nat.RecursiveIn.subst h₂.1
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  apply Nat.RecursiveIn.subst h
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact h₁.2

end Positive_Trees
