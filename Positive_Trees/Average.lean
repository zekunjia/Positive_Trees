module

public import Positive_Trees.Hit

@[expose] public section

namespace Positive_Trees.Average

open Hit

noncomputable def fail (E : Set RealCode → Prop) (n t : ℕ) (c : Fin t) :
    Finset (Group n → Fin t) := by
  classical
  exact Finset.univ.filter (fun z => ¬ E {x | z (bits n x) = c})

variable {E : Set RealCode → Prop} {n t : ℕ}

theorem mem_fail {c : Fin t} {z : Group n → Fin t} :
    z ∈ fail E n t c ↔ ¬ E {x | z (bits n x) = c} := by
  classical
  simp [fail]

private theorem sum_strict (ht : 0 < t) (a b : ℕ) (f g : Fin t → ℕ)
    (h : ∀ i, a * f i < b * g i) :
    a * (∑ i, f i) < b * (∑ i, g i) := by
  have aux (S : Finset (Fin t)) :
      a * (∑ i ∈ S, f i) + S.card ≤ b * (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.mul_add, Nat.mul_add]
      have := h i
      omega
  have total := aux Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at total
  omega

theorem all_colors (ht : 0 < t)
    (h : ∀ c, t * (fail E n t c).card < t ^ (2 ^ n)) :
    ∃ z : Group n → Fin t, ∀ c, E {x | z (bits n x) = c} := by
  classical
  have total := sum_strict ht t (t ^ (2 ^ n)) (fun c => (fail E n t c).card)
    (fun _ => 1) (fun c => by simpa only [Nat.mul_one] using h c)
  have eq : (∑ _ : Fin t, (1 : ℕ)) = t := by simp
  rw [eq, Nat.mul_comm (t ^ (2 ^ n)) t] at total
  have small : (Finset.univ.biUnion (fail E n t)).card < t ^ (2 ^ n) :=
    lt_of_le_of_lt Finset.card_biUnion_le (Nat.lt_of_mul_lt_mul_left total)
  by_contra! bad
  have full : Finset.univ ⊆ Finset.univ.biUnion (fail E n t) := by
    intro z _
    obtain ⟨c, hc⟩ := bad z
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, mem_fail.mpr hc⟩
  have absurd := (Finset.card_le_card full).trans_lt small
  rw [Finset.card_univ, card_vectors] at absurd
  exact Nat.lt_irrefl _ absurd

theorem small_fiber (ht : 0 < t) (z : Group n → Fin t) :
    ∃ c, t * (Finset.univ.filter (fun v => z v = c)).card ≤ 2 ^ n := by
  by_contra! bad
  have total := sum_strict ht (2 ^ n) t (fun _ => 1)
    (fun c => (Finset.univ.filter (fun v => z v = c)).card)
    (fun c => by simpa only [Nat.mul_one] using bad c)
  rw [Finset.sum_card_fiberwise_eq_card_filter] at total
  have eq : (∑ _ : Fin t, (1 : ℕ)) = t := by simp
  rw [eq, Nat.mul_comm (2 ^ n) t] at total
  simp [Hit.Group] at total

theorem cover (ht : 0 < t) (h : ∀ c, t * (fail E n t c).card < t ^ (2 ^ n)) :
    ∃ ws : List Word, (∀ w ∈ ws, w.length = n) ∧ t * ws.length ≤ 2 ^ n ∧
      E {x | seg x n ∈ ws} := by
  obtain ⟨z, hz⟩ := all_colors ht h
  obtain ⟨c, hc⟩ := small_fiber ht z
  let S := Finset.univ.filter (fun v => z v = c)
  let ws := S.toList.map List.ofFn
  refine ⟨ws, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact List.length_ofFn
  · rw [show ws.length = S.card by simp [ws]]
    exact hc
  · have eq : {x | seg x n ∈ ws} = {x | z (bits n x) = c} := by
      ext x
      change List.ofFn (bits n x) ∈ S.toList.map List.ofFn ↔ _
      constructor
      · intro hx
        obtain ⟨v, hv, he⟩ := List.mem_map.mp hx
        rw [List.ofFn_injective he] at hv
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
      · intro hx
        exact List.mem_map.mpr ⟨bits n x,
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
    rw [eq]
    exact hz c

theorem small_cover (E : Set RealCode → Prop) (n e : ℕ)
    (h : ∀ c : Fin (2 ^ (e+4)),
      2 ^ (e+4) * (fail E n (2 ^ (e+4)) c).card < (2 ^ (e+4)) ^ (2 ^ n)) :
    ∃ ws : List Word, (∀ w ∈ ws, w.length = n) ∧ 2 ^ (e+3) * ws.length ≤ 2 ^ n ∧
      E {x | seg x n ∈ ws} := by
  obtain ⟨ws, hw, hcard, hE⟩ := cover (Nat.two_pow_pos _) h
  exact ⟨ws, hw, (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (show e+3 ≤ e+4 by omega))).trans hcard, hE⟩

end Positive_Trees.Average
