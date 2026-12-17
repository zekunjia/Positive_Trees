module

public import Positive_Trees.AdviceForward
public import Positive_Trees.AdviceObstruction
public import Positive_Trees.AdviceSearch

@[expose] public section

namespace Positive_Trees.CompactGame

variable {ε : ℝ} {k : ℕ}

/-- The reverse reduction holds exactly when k−1 labels do not fit. -/
theorem prob_to_error_iff (hk : 2 ≤ k) (he : ε < 1) :
    ProbToError ε k oracleEval ↔ ¬ Fits (k-1) ε := by
  exact ⟨fun h hf => prob_not_to_error hk he hf h,
    fun hn => prob_to_error oracleSimulation hk (not_fits_iff.mp hn)⟩

def Equivalent (ε : ℝ) (k : ℕ) : Prop :=
  ErrorToProb k ε oracleEval ∧ ProbToError ε k oracleEval

def LeastFit (ε : ℝ) (k : ℕ) : Prop :=
  2 ≤ k ∧ Fits k ε ∧ ∀ j, 2 ≤ j → j < k → ¬ Fits j ε

private theorem fits_lt {j : ℕ} (hj : 0 < j) (lt : j < k) (h : Fits j ε) : Fits k ε := by
  have h₁ : (0 : ℝ) < j := by exact_mod_cast hj
  have h₂ : (j : ℝ) < k := by exact_mod_cast lt
  have h₃ : 1 / (j : ℝ) ≤ ε := h.elim le_of_lt (fun he => he.1.ge)
  exact Or.inl ((one_div_lt_one_div_of_lt h₁ h₂).trans_le h₃)

/-- For each fixed error parameter, the equivalent one-exclusion problem has
the least k ≥ 2 with 1/k < ε or equality and k a power of two. -/
theorem equivalent_iff (hk : 2 ≤ k) (he : ε < 1) :
    Equivalent ε k ↔ LeastFit ε k := by
  rw [Equivalent, error_to_prob_iff hk, prob_to_error_iff hk he]
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨hk,h,fun j hj lt fj => hn ?_⟩
    rcases (show j ≤ k-1 by omega).eq_or_lt with eq | l
    · exact eq ▸ fj
    · exact fits_lt (by omega) l fj
  · rintro ⟨_,h,least⟩
    refine ⟨h,fun hf => ?_⟩
    by_cases h₁ : 2 ≤ k-1
    · exact least _ h₁ (by omega) hf
    rw [show k-1 = 1 by omega] at hf
    have le : 1 / ((1 : ℕ) : ℝ) ≤ ε := hf.elim le_of_lt (fun t => t.1.ge)
    norm_num at le
    exact he.not_ge le

theorem exists_unique_degree (hpos : 0 < ε) (he : ε < 1) :
    ∃! k : ℕ, 2 ≤ k ∧ Equivalent ε k := by
  classical
  have ex : ∃ k : ℕ, 2 ≤ k ∧ Fits k ε := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n+2,by omega,Or.inl ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(n+2 : ℕ)), mul_comm]
    exact (div_lt_iff₀ hpos).mp (hn.trans (by push_cast; linarith))
  let r := Nat.find ex
  obtain ⟨hr,hf⟩ := Nat.find_spec ex
  refine ⟨r,⟨hr,(equivalent_iff hr he).mpr ⟨hr,hf,?_⟩⟩,?_⟩
  · exact fun j hj l h => Nat.find_min ex l ⟨hj,h⟩
  · rintro j ⟨hj,hj'⟩
    obtain ⟨_,fj,minj⟩ := (equivalent_iff hj he).mp hj'
    exact le_antisymm (le_of_not_gt fun h => minj r hr h hf) (Nat.find_min' ex ⟨hj,fj⟩)

/-- A non-dyadic reciprocal requires one additional label. -/
theorem reciprocal_succ (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r) :
    Equivalent (1 / (k : ℝ)) (k+1) := by
  have lt : 1 / (k : ℝ) < 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < k), one_mul]
    exact_mod_cast (show 1 < k by omega)
  have k' : 2 ≤ k+1 := by omega
  rw [Equivalent, error_to_prob_iff k', prob_to_error_iff k' lt, Nat.add_sub_cancel,
    not_fits_iff]
  refine ⟨Or.inl ?_,Or.inr ⟨rfl,hnd⟩⟩
  exact one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < k))
    (by exact_mod_cast Nat.lt_succ_self k)

/-- Compact advice at error 1/3 is LT-equivalent to a single exclusion among four labels. -/
theorem third_equiv_four : Equivalent (1/3) 4 := by
  have h : ¬ ∃ r : ℕ, 3 = 2^r := by
    rintro ⟨n,hn⟩
    have hd : 3 ∣ 2^n := hn ▸ dvd_refl _
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  simpa using reciprocal_succ (by decide) h

/-- Both adaptive reduction thresholds, relative to the least admissible alphabet. -/
theorem classification {r : ℕ} (he : ε < 1) (hr : LeastFit ε r) (hk : 2 ≤ k) :
    (ErrorToProb k ε oracleEval ↔ r ≤ k) ∧
    (ProbToError ε k oracleEval ↔ k ≤ r) := by
  obtain ⟨h₂, h, minr⟩ := hr
  have fits (j : ℕ) (hj : 0 < j) : Fits j ε ↔ r ≤ j := by
    constructor
    · intro f
      by_contra! lt
      by_cases hj' : 2 ≤ j
      · exact minr j hj' lt f
      rw [show j = 1 by omega] at f
      have le : 1 / ((1 : ℕ) : ℝ) ≤ ε := f.elim le_of_lt (fun t => t.1.ge)
      norm_num at le
      exact he.not_ge le
    · intro le
      rcases le.eq_or_lt with eq | lt
      · exact eq ▸ h
      · exact fits_lt (by omega) lt h
  rw [error_to_prob_iff hk, prob_to_error_iff hk he, fits k (by omega),
    fits (k-1) (by omega)]
  omega

end Positive_Trees.CompactGame
