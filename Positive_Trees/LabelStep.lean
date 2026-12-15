module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Positive_Trees.LabelStep

open Finset

/-- Comparing a product to the product of its coordinatewise upper bounds
costs at most the sum of the deficits times the remaining upper bounds. -/
private theorem deficits {t : ℕ} (r : Fin t → ℚ) (m : ℚ) (hn : ∀ b, 0 ≤ r b)
    (hm : ∀ b, r b ≤ m) (hm₀ : 0 ≤ m) (s : Finset (Fin t)) :
    m ^ s.card * (m - ∑ b ∈ s, (m - r b)) ≤ m * ∏ b ∈ s, r b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [card_insert_of_notMem hb, pow_succ, sum_insert hb, prod_insert hb]
    have h := Finset.sum_nonneg (s := s) (fun i _ => sub_nonneg.mpr (hm i))
    have aux := mul_nonneg (sub_nonneg.mpr (hm b)) h
    calc
      _ ≤ m ^ s.card * (r b * (m - ∑ i ∈ s, (m - r i))) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm₀ _)
        linarith
      _ = r b * (m ^ s.card * (m - ∑ i ∈ s, (m - r i))) := by ring
      _ ≤ r b * (m * ∏ i ∈ s, r i) := mul_le_mul_of_nonneg_left ih (hn b)
      _ = _ := by ring

/-- If the largest ratio is close to one, its extra occurrences in the
blank half of the palette pay for all deficits in the prescribed half. -/
theorem bound {t : ℕ} (ht : 2 ≤ t) (r : Fin t → ℚ) (m : ℚ)
    (hn : ∀ b, 0 ≤ r b) (hs : ∑ b, r b = (t : ℚ)) (hm : ∀ b, r b ≤ m)
    (h₁ : 1 ≤ m) (h₂ : m ≤ 1 + 1 / (t : ℚ)^2) :
    1 ≤ m^t * ∏ b, r b := by
  have ht₀ : (0 : ℚ) < t := Nat.cast_pos.mpr (by omega)
  have d : 0 ≤ m - 1 := sub_nonneg.mpr h₁
  have small : (m - 1) * (t : ℚ)^2 ≤ 1 :=
    (le_div_iff₀ (pow_pos ht₀ 2)).mp (by linarith)
  have hsq := mul_le_mul_of_nonneg_right small d
  have cross := mul_nonneg ht₀.le (sq_nonneg (m - 1))
  have hprod : 1 ≤ (1 + (t : ℚ) * (m - 1)) * (m - ((t : ℚ) * m - t)) := by
    linarith only [hsq, cross]
  have hm₀ : 0 ≤ m := zero_le_one.trans h₁
  have hdef := deficits r m hn hm hm₀ univ
  rw [card_univ, Fintype.card_fin, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs] at hdef
  have hsign : 0 ≤ m - ((t : ℚ) * m - t) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (add_nonneg zero_le_one
      (mul_nonneg ht₀.le d)) h.le
    linarith
  have hpow := one_add_mul_le_pow (show (-2 : ℚ) ≤ m - 1 by linarith) t
  rw [add_sub_cancel] at hpow
  have hle : m ≤ m^t := by
    exact le_self_pow₀ h₁ (by omega)
  exact hprod.trans ((mul_le_mul_of_nonneg_right hpow hsign).trans
    (hdef.trans (mul_le_mul_of_nonneg_right hle (prod_nonneg (fun i _ => hn i)))))

private theorem some_gain {α : Type} [Fintype α] [Nonempty α] (g : α → ℚ)
    (hn : ∀ i, 0 ≤ g i) (h : 1 ≤ ∏ i, g i) : ∃ i, 1 ≤ g i := by
  classical
  by_contra! hs
  obtain ⟨i⟩ := ‹Nonempty α›
  have hrest : (∏ j ∈ univ.erase i, g j) ≤ 1 :=
    prod_le_one₀ (fun j _ => hn j) (fun j _ => (hs j).le)
  rw [← prod_erase_mul univ g (mem_univ i)] at h
  exact (hs i).not_ge (h.trans (mul_le_of_le_one_left (hn i) hrest))

private def fill {t : ℕ} (b : Fin t) (u : Fin (t+t)) : Fin t :=
  Fin.addCases (motive := fun _ => Fin t) id (fun _ => b) u

private theorem offsets {t : ℕ} [NeZero (t+t)] (a : Fin (t+t)) (b : Fin t) (r : Fin t → ℚ) :
    (∏ s : Fin (t+t), r (fill b (a - s))) = (r b)^t * ∏ j, r j := by
  rw [Fintype.prod_equiv (Equiv.subLeft a) (fun s => r (fill b (a - s)))
    (fun s => r (fill b s)) (fun _ => rfl),
    Fin.prod_univ_add]
  simp only [fill, Fin.addCases_left, Fin.addCases_right, id_eq, prod_const,
    card_univ, Fintype.card_fin]
  exact mul_comm _ _

/-- Either taking maximizing labels gives a definite gain, or a common
injection respects all requests without decreasing their joint product. -/
theorem step {t : ℕ} (ht : 2 ≤ t) {B : Type} [Fintype B] (a : B → Fin (2*t))
    (r : B → Fin t → ℚ) (hn : ∀ i b, 0 ≤ r i b) (hs : ∀ i, ∑ b, r i b = (t : ℚ)) :
    (∃ f : B → Fin t, 1 + 1 / (t : ℚ)^2 ≤ ∏ i, r i (f i)) ∨
    ∃ (f : B → Fin t) (π : Fin t → Fin (2*t)), Function.Injective π ∧
      (∀ i b, π b = a i → f i = b) ∧ 1 ≤ ∏ i, r i (f i) := by
  classical
  let _ : NeZero t := ⟨by omega⟩
  let _ : NeZero (t+t) := ⟨by omega⟩
  revert a
  rw [two_mul]
  intro a
  choose m _ hm using fun i => exists_max_image univ (r i) univ_nonempty
  have hmax (i : B) : 1 ≤ r i (m i) := by
    have h := sum_le_sum (hm i)
    rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left (by simpa using h)
      (show (0 : ℚ) < t from Nat.cast_pos.mpr (by omega))
  by_cases big : ∃ i, 1 + 1 / (t : ℚ)^2 ≤ r i (m i)
  · obtain ⟨i, hi⟩ := big
    left
    refine ⟨m, hi.trans ?_⟩
    rw [← prod_erase_mul univ (fun j => r j (m j)) (mem_univ i)]
    exact le_mul_of_one_le_left (hn _ _) (one_le_prod₀ (fun j _ => hmax j))
  right
  let f (s : Fin (t+t)) (i : B) := fill (m i) (a i - s)
  have hprod : 1 ≤ ∏ s, ∏ i, r i (f s i) := by
    rw [prod_comm]
    apply one_le_prod₀
    intro i _
    unfold f
    rw [offsets]
    exact bound ht (r i) _ (hn i) (hs i) (fun b => hm i b (mem_univ b)) (hmax i)
      (le_of_not_ge fun h => big ⟨i,h⟩)
  obtain ⟨s, h⟩ := some_gain _ (fun _ => prod_nonneg (fun _ _ => hn _ _)) hprod
  refine ⟨f s, fun b => Fin.castAdd t b + s, ?_, ?_, h⟩
  · exact fun _ _ e => Fin.castAdd_injective t t (add_right_cancel e)
  · intro i b hb
    unfold f
    rw [← hb, add_sub_cancel_right]
    simp [fill]

end Positive_Trees.LabelStep
