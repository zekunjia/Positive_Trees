module

public import Positive_Trees.DegreeCoding
public import Positive_Trees.PAFamily
public import Positive_Trees.RandomStep

@[expose] public section

namespace Positive_Trees

open Fair

private theorem even_bound (r j : ℕ) :
    1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (DNCFamily.codes r j)) x} := by
  have h : 1 - 1 / (2 : ℝ)^r = (2^r - 1) / 2^r := by
    rw [sub_div, div_self (by positivity)]
  rw [Nat.cast_pow, Nat.cast_ofNat, h]
  apply measure_ge_of_levels (DNCFamily.closed r j)
  intro n
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (width _ _ : ℝ)]
  have hone : 1 ≤ 2^r := Nat.one_le_two_pow
  exact_mod_cast DNCFamily.bound r j n

theorem interleave_blocks (r : ℕ) {b : ℕ → RealCode} (hb : Computable₂ b)
    (ht : ∀ j, Closed (unpack (b j)))
    (hm : ∀ j, 1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (b j)) x}) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, c (2*j) = DNCFamily.codes r j) ∧ (∀ j, c (2*j+1) = b j) := by
  let c (i : ℕ) := if i % 2 = 0 then DNCFamily.codes r (i / 2) else b (i / 2)
  have hc : Computable₂ c := by
    have hi : Primrec (fun p : ℕ × ℕ => p.1 / 2) := Primrec.nat_div.comp .fst (.const 2)
    have h : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0)
    apply (Computable.cond h.decide.to_comp ((DNCFamily.uniform r).comp hi.to_comp .snd)
      (hb.comp hi.to_comp .snd)).of_eq
    intro p
    simp only [c, Bool.cond_decide, ite_apply]
  refine ⟨c, hc, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · unfold c
    split
    · exact DNCFamily.closed _ _
    · exact ht _
  · unfold c
    split
    · exact even_bound _ _
    · exact hm _
  · simp [c]
  · simp [c, show (2*j+1) / 2 = j by omega]

/-- Even rows impose diagonal avoidance; the odd rows code the prescribed Π⁰₂ set. -/
theorem assemble_rows (r : ℕ) {Z : RealCode} (hZ : IsPi02 Z) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, c (2*j) = DNCFamily.codes r j) ∧
      (∀ j, μ.real {x | Path (unpack (c (2*j+1))) x} = 1 - 1 / ((2^r : ℕ) : ℝ) ↔
        Z j = true) := by
  obtain ⟨b, hb, ht, hm, he⟩ := code_endpoint_rows r hZ
  obtain ⟨c, hc, htc, hmc, heven, hodd⟩ := interleave_blocks r hb ht hm
  refine ⟨c, hc, htc, hmc, heven, fun j => ?_⟩
  rw [hodd]
  exact he j

end Positive_Trees
