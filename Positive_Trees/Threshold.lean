module

public import Positive_Trees.Hit

@[expose] public section

namespace Positive_Trees.Hit

variable {t p q r s : ℕ}

theorem threshold_mono (ht : 2 ≤ t) (hrs : r ≤ s)
    (h : q * (t-1) ^ r < p * t ^ r) : q * (t-1) ^ s < p * t ^ s := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_right ih (by omega))

private theorem binomial (a m : ℕ) :
    (a + m) * a ^ m ≤ a * (a+1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = ((a + m) * a ^ m) * a + a * a ^ m := by
        rw [Nat.add_succ, Nat.succ_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm a (a ^ m)]
      _ ≤ (a * (a+1) ^ m) * a + a * (a+1) ^ m := by
        exact Nat.add_le_add (Nat.mul_le_mul_right a ih)
          (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ a) m))
      _ = _ := by rw [← Nat.mul_succ, Nat.mul_assoc, Nat.pow_succ]

theorem sufficient (ht : 2 ≤ t) (hp : 0 < p) (q : ℕ) :
    q * (t-1) ^ (q*(t-1)) < p * t ^ (q*(t-1)) := by
  let a := t - 1
  have ha : 0 < a := by unfold a; omega
  have hs : a + 1 = t := by unfold a; omega
  let m := q * a
  have bound := binomial a m
  rw [hs] at bound
  have small : a * (q * a ^ m) < a * t ^ m := by
    rw [← Nat.mul_assoc, Nat.mul_comm a q]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show m < a + m by omega)
      (Nat.pow_pos ha)) bound
  have goal : t ^ m ≤ p * t ^ m := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (t ^ m) hp
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left small) goal

theorem eventually_many {K : Set RealCode} (h : K.Infinite) (m : ℕ) :
    ∃ N, ∀ n ≥ N, m ≤ (occupied K ∅ n).card := by
  obtain ⟨A, hA, hcard⟩ := h.exists_subset_card_eq m
  obtain ⟨N, hn⟩ := separate A.finite_toSet
  refine ⟨N, fun n hN => ?_⟩
  have sub : A.image (bits n) ⊆ occupied K ∅ n := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact mem_occupied.mpr ⟨x, hA hx, Set.notMem_empty x, rfl⟩
  rw [← hcard, ← Finset.card_image_of_injOn (f := bits n) (hn n hN)]
  exact Finset.card_le_card sub

theorem occupied_finite {K : Set RealCode} (h : K.Finite) (n : ℕ) :
    (occupied K ∅ n).card ≤ h.toFinset.card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (f := bits n) (s := h.toFinset))
  intro v hv
  obtain ⟨x, hx, _, rfl⟩ := mem_occupied.mp hv
  exact Finset.mem_image.mpr ⟨x, h.mem_toFinset.mpr hx, rfl⟩

theorem infinite_iff (K : Set RealCode) :
    K.Infinite ↔ ∀ t ≥ 2, ∀ p q : ℕ, 0 < p → p < q →
      ∃ N, ∀ n ≥ N, W0 K ∅ t p q n := by
  constructor
  · intro h t ht p q hp _
    obtain ⟨N, hN⟩ := eventually_many h (q * (t-1))
    exact ⟨N, fun n hn => (w0_iff (by omega)).mpr
      (threshold_mono ht (hN n hn) (sufficient ht hp q))⟩
  · intro tests finite
    let m := finite.toFinset.card
    obtain ⟨N, hN⟩ := tests 2 le_rfl 1 (2 ^ (m+1)) (by decide) (Nat.one_lt_two_pow (by omega))
    have fail := (w0_iff (by decide : 0 < 2)).mp (hN N le_rfl)
    have bd : (occupied K ∅ N).card ≤ m + 1 :=
      (occupied_finite finite N).trans (Nat.le_succ m)
    have bad := threshold_mono le_rfl bd fail
    simp at bad

end Positive_Trees.Hit
