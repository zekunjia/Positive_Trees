module

public import Positive_Trees.Introreducible
public import Positive_Trees.Profile

public section

namespace Positive_Trees.Flexible

open Fair

private theorem subset_computes {D A : RealCode} (hd : computes {tape A} D)
    (ht : ∀ n, ∃! k, D (Nat.pair n k) = true) :
    ∃ Y : RealCode, (∀ i, Y i = true → D i = true) ∧ SameDegree Y A := by
  let Y : RealCode := fun p => D p && decide (p.unpair.1 % 2 = (A (p.unpair.1 / 2)).toNat)
  refine ⟨Y, fun i h => (Bool.and_eq_true_iff.mp h).1, ?_, ?_⟩
  · have hp : PrimrecRel (fun i j : ℕ => j / 2 = i) :=
      Primrec.eq.comp (Primrec.nat_div.comp .snd (.const 2)) .fst
    have ex (i) : ∃ p, Y p = true ∧ p.unpair.1 / 2 = i := by
      let n := 2*i + (A i).toNat
      obtain ⟨k, hk, _⟩ := ht n
      have hn : n / 2 = i := by unfold n; cases A i <;> simp; omega
      have hm : n % 2 = (A i).toNat := by unfold n; cases A i <;> simp
      exact ⟨Nat.pair n k, by simp [Y, hk, hn, hm]⟩
    obtain ⟨w, hw, hs⟩ := find_entry hp ex
    have pr : Primrec (fun p : ℕ => p.unpair.1 % 2) :=
      Primrec.nat_mod.comp (Primrec.fst.comp .unpair) (.const 2)
    apply Nat.RecursiveIn.of_eq ((Total.prim pr).comp hw)
    intro i
    obtain ⟨hy, hi⟩ := hs i
    have h : (w i).unpair.1 % 2 = (A i).toNat := by
      simpa [hi] using of_decide_eq_true (Bool.and_eq_true_iff.mp hy).2
    simp [tape, h]
  · have self : Total {tape A} (fun i => (A i).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    have hD : Total {tape A} (fun i => (D i).toNat) := hd
    have hp : Primrec (fun p : ℕ => if p.unpair.1.unpair.1 % 2 = p.unpair.2.unpair.2
        then p.unpair.2.unpair.1 else 0) := by
      have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
      exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp l)
        (.const 2)) (Primrec.snd.comp r)) (Primrec.fst.comp r) (.const 0)
    have div : Primrec (fun p : ℕ => p.unpair.1 / 2) :=
      Primrec.nat_div.comp (Primrec.fst.comp .unpair) (.const 2)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair
      (hD.pair (self.comp (.prim div)))))
    intro i
    by_cases h : i.unpair.1 % 2 = (A (i.unpair.1 / 2)).toNat <;> simp [Y, tape, h]

private theorem gap_profile {D Z : RealCode} (hd : computes {tape Z} D)
    (hk : computes {tape Z} halting) (ht : ∀ n, ∃! k, D (Nat.pair n k) = true)
    (hb : ∀ Y : RealCode, (∀ i, Y i = true → D i = true) →
      {i | Y i = true}.Infinite → computes {tape Y} Z) (A : RealCode) :
    profile D A ↔ SameDegree A halting ∨ computes {tape A} Z := by
  constructor
  · rintro ⟨Y, hy, ha⟩
    by_cases h : {i | Y i = true}.Finite
    · exact Or.inl ⟨lift_computation ha.2 (merge_left _ _),
        lift_computation (merge_computes (finite_computes h)) ha.1⟩
    · exact Or.inr (lift_computation (lift_computation ha.2 (merge_right _ _)) (hb Y hy h))
  · rintro (h | h)
    · have he : computes {tape halting} (fun _ => false) := finite_computes (by simp)
      exact ⟨_, by simp, lift_computation (merge_left _ _) h.2,
        lift_computation h.1 (merge_computes he)⟩
    · obtain ⟨Y, hy, hay⟩ := subset_computes (lift_computation h hd) ht
      exact ⟨Y, hy, lift_computation (merge_right _ _) hay.1,
        computes_merge (lift_computation h hk) hay.2⟩

/-- For any Σ⁰₂ set Z computing K, the saturated/full separators can realize exactly
the degree of K and the cone above Z, with no intermediate rows and one extractor. -/
theorem realize_gap {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {Z : RealCode} (hz : IsPi02 (fun i => !(Z i))) (hk : computes {tape Z} halting) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, endpointRows d c j = !(Separator.fullRows c j)) ∧
      {j | Separator.fullRows c j = false ∧ saturatedRows d c j = false}.Infinite ∧
      (∀ A, sepSpectrum (endpointRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        SameDegree A halting) ∧
      (∀ A, sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        SameDegree A halting ∨ computes {tape A} Z) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨D, hD, hdZ, htD, hb⟩ := introreducible_graph hz hk
  obtain ⟨c, hc, ht, hm, he, hf, hs, p, h⟩ := realize_profile hd hp hD
  refine ⟨c, hc, ht, hm, he, ?_, ?_, fun A => (hs A).trans (gap_profile hdZ hk htD hb A), p, h⟩
  · intro fin
    obtain ⟨n, hn⟩ := fin.bddAbove
    obtain ⟨k, hk, _⟩ := htD (n+1)
    let j := Nat.pair (n+1) k
    have hj : 2*j+1 ≤ n := hn (show Separator.fullRows c (2*j+1) = false ∧
        saturatedRows d c (2*j+1) = false by
      have hj' : D j = true := hk
      simpa [show (2*j+1) / 2 = j by omega, hj'] using hf (2*j+1))
    have : n+1 ≤ j := Nat.left_le_pair _ _
    omega
  · let N : RealCode := fun i => !(Separator.fullRows c i)
    have cover (y : RealCode) (hy : ∀ j, Path (unpack (c j)) (row y j)) :
        ∃ q ∈ [p], ComputesDNC d y q := ⟨p, by simp, h y hy⟩
    have H : SameDegree N halting :=
      ⟨Separator.nonfull_computes_halting hd hc ht hm [p] cover,
        Separator.flip (Separator.full_rows_equiv_halting hd hc ht hm [p] cover).2⟩
    intro A
    rw [funext he]
    constructor
    · rintro ⟨X, hl, hu, hx⟩
      have eq : X = N := funext fun i => Bool.eq_iff_iff.mpr ⟨hu i, hl i⟩
      rw [eq] at hx
      exact degree_trans ⟨hx.2, hx.1⟩ H
    · intro ha
      exact ⟨N, fun _ h => h, fun _ h => h, degree_trans H ⟨ha.2, ha.1⟩⟩

/-- The exact/full spectrum can be {0′} while the saturated/full spectrum is
{0′} together with the cone above 0″. -/
theorem second_jump_gap {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, endpointRows d c j = !(Separator.fullRows c j)) ∧
      {j | Separator.fullRows c j = false ∧ saturatedRows d c j = false}.Infinite ∧
      (∀ A, sepSpectrum (endpointRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        SameDegree A halting) ∧
      (∀ A, sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        SameDegree A halting ∨ computes {tape A} (oracleJump halting)) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p :=
  realize_gap hd hp jump_complement_pi02 (jump_computes halting)

end Positive_Trees.Flexible
