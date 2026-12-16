module

public import Positive_Trees.JumpBounds
public import Positive_Trees.WttJoint

public section

namespace Positive_Trees.Independence

open Fair BoundedUse

private theorem via {X Y Z : RealCode} (hx : computes {tape X} Y)
    (hy : computes {tape Y} Z) : computes {tape X} Z := by
  apply Nat.RecursiveIn.subst hy
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  exact hx

private theorem flip_degree (Z : RealCode) : SameDegree (fun i => !(Z i)) Z :=
  ⟨by simpa using (complement (fun i => !(Z i))).to_computes, (complement Z).to_computes⟩

private theorem pi02_union {X Y : RealCode} (hx : IsPi02 X) (hy : IsPi02 Y) :
    IsPi02 (fun i => X i || Y i) := by
  obtain ⟨f, hf, he⟩ := pi02_forall hx
  obtain ⟨g, hg, hd⟩ := pi02_forall hy
  have plus : Primrec (fun p : ℕ => p.unpair.1 + p.unpair.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)
  have h := (Total.prim plus).comp
    ((hf.comp (.pair .left (.comp .left .right))).pair
      (hg.comp (.pair .left (.comp .right .right))))
  apply pi02_of_forall h
  intro i
  simp only [Nat.unpair_pair, Bool.or_eq_true, he, hd]
  constructor
  · rintro (hx|hy) n
    · have := hx n.unpair.1
      omega
    · have := hy n.unpair.2
      omega
  · intro h
    by_contra! hbad
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hbad
    simpa [hj, hk] using h (Nat.pair j k)

private theorem all_pi02 : IsPi02 (fun _ => true) :=
  ⟨fun _ _ _ => true, .const true, by simp⟩

private theorem realize_padded {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {A P B : RealCode} (hA : IsPi02 A) (hP : IsPi02 P) (hB : IsPi02 B)
    (hk : computes {tape A} halting) (ha : computes {tape A} P)
    (hi : computes {tape (fun i => P i && !(B i))} halting) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) A ∧
      SameDegree (saturatedRows d c) (fun i => P i && !(B i)) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  have he : SameDegree (merge A P) A := ⟨(merge_left _ _).to_computes, merge_computes ha⟩
  have hs := pad_wtt A P B
  have hi' := via hs.2.to_computes hi
  obtain ⟨c, hc, ht, hm, hu, hv, h⟩ := realize_joint_degrees hd hp
    (merge_pi02 hA hP) (merge_pi02 all_pi02 hB) (via he.1 hk) hi'
  exact ⟨c, hc, ht, hm, degree_trans hu he,
    degree_trans hv ⟨hs.2.to_computes, hs.1.to_computes⟩, h⟩

/-- Any two Π⁰₂ sets computing the halting set can independently prescribe
the Turing degrees of the exact and finitely saturated rows, with one extractor. -/
theorem realize_independent_degrees {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {A Z : RealCode} (hA : IsPi02 A) (hZ : IsPi02 Z)
    (hk : computes {tape A} halting) (hl : computes {tape Z} halting) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) A ∧
      SameDegree (saturatedRows d c) Z ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  have hz := flip_degree Z
  obtain ⟨c, hc, ht, hm, he, hs, h⟩ := realize_padded hd hp hA all_pi02 hZ hk
    (Total.const 1) (by simpa using via hz.1 hl)
  exact ⟨c, hc, ht, hm, he, degree_trans hs (by simpa using hz), h⟩

/-- One extractor can coexist with exact rows of degree 0″ and finitely saturated
rows of strictly lower degree 0′. -/
theorem exact_second_saturated_first {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) (oracleJump halting) ∧
      SameDegree (saturatedRows d c) halting ∧
      ¬computes {tape (saturatedRows d c)} (endpointRows d c) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  have hj := flip_degree (oracleJump halting)
  obtain ⟨c, hc, ht, hm, he, hs, h⟩ := realize_independent_degrees hd hp
    jump_complement_pi02 halting_pi02 (via hj.1 (jump_computes halting))
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
  have hu := degree_trans he hj
  exact ⟨c, hc, ht, hm, hu, hs, fun hf =>
    not_computes_jump halting (via hs.2 (via hf hu.1)), h⟩

/-- With the exact degree fixed at 0′, the saturated degrees are exactly those
of Π⁰₂ sets computing the halting set. -/
theorem exact_first_saturated_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    (D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) halting ∧ SameDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ Z : RealCode, IsPi02 Z ∧ computes {tape Z} halting ∧ SameDegree Z D := by
  constructor
  · intro h
    obtain ⟨P, B, _, hB, _, hi, he, hs⟩ := (joint_degree_iff hd hp halting D).mp h
    have hz : IsPi02 (fun i => !(P i && !(B i))) := by
      simpa using pi02_union (pi02_of_halting (Separator.flip he.2)) hB
    have hu := flip_degree (fun i => P i && !(B i))
    exact ⟨_, hz, via hu.1 hi, degree_trans hu hs⟩
  · rintro ⟨Z, hz, hk, hu⟩
    obtain ⟨c, hc, ht, hm, he, hs, p, h⟩ := realize_independent_degrees hd hp
      halting_pi02 hz (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) hk
    exact ⟨c, hc, ht, hm, he, degree_trans hs hu, [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

/-- Fixing the exact degree at 0″ leaves every possible saturated degree available. -/
theorem exact_second_saturated_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    (D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) (oracleJump halting) ∧
      SameDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ P B : RealCode, IsPi02 P ∧ IsPi02 B ∧
      computes {tape (fun i => P i && !(B i))} halting ∧
      SameDegree (fun i => P i && !(B i)) D := by
  constructor
  · intro h
    obtain ⟨P, B, hP, hB, _, hi, _, hs⟩ :=
      (joint_degree_iff hd hp (oracleJump halting) D).mp h
    exact ⟨P, B, hP, hB, hi, hs⟩
  · rintro ⟨P, B, hP, hB, hi, hs⟩
    have hj := flip_degree (oracleJump halting)
    obtain ⟨c, hc, ht, hm, he, hu, p, h⟩ := realize_padded hd hp
      jump_complement_pi02 hP hB (via hj.1 (jump_computes halting))
      (via hj.1 (pi02_le_jump hP)) hi
    exact ⟨c, hc, ht, hm, degree_trans he hj, degree_trans hu hs,
      [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

end Positive_Trees.Independence
