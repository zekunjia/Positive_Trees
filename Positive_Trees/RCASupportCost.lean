module

public import Positive_Trees.RCABase
import Mathlib.Tactic.NormNum

public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M] {T : M → Prop} {a b k : M} {m : M → M}

private theorem support_scale {d n H : M} (ha : 1 ≤ a) (hab : a ≤ b) (hd : n + d = H) :
    2 * cap a b k n * E (2*d) = E (grid (k+1) H - ceil a b n) := by
  have hceil : ceil a b n ≤ grid k n := by
    apply (ceil_le (zero_lt_one.trans_le (ha.trans hab))).mpr
    apply (mul_le_mul_of_nonneg_right hab zero_le).trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    unfold grid
    rw [two_mul]
    exact le_trans (le_trans le_self_add le_add_self) le_self_add
  have hg : grid (k+1) H = grid k n + 2*d + 1 := by rw [← hd]; unfold grid; ring
  unfold cap
  rw [mul_assoc, ← E_add, tsub_add_eq_add_tsub hceil, ← E_succ, hg,
    tsub_add_eq_add_tsub (hceil.trans le_self_add)]

private theorem support_merge {p l r c₁ c₂ d : M} (eq : l + r = 4*p)
    (hl : 2 * l * E (2*d) ≤ c₁) (hr : 2 * r * E (2*d) ≤ c₂) :
    2 * p * E (2*(d+1)) ≤ c₁ + c₂ := by
  apply le_trans _ (add_le_add hl hr)
  rw [← add_mul, ← mul_add, eq, mul_add, mul_one, E_add]
  have h2 : E (2 : M) = 4 := by
    rw [← one_add_one_eq_two, E_succ, E_one]
    norm_num
  rw [h2]
  exact le_of_eq (by ring)

/-- The support of an internal flow retains the exponent and half the cut bound. -/
theorem flow_bound (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, Trial T a b k H m) : Bound (fun x => 0 < x ∧ 0 < m x) a b (k+1) := by
  intro H c cut
  let good (d x : M) := 2 * m x * E (2*d) ≤ get c x
  have step (d x : M) (hx : 0 < x) (hd : ht x + d = H)
      (ih : ∀ z, d = z+1 → good z (2*x) ∧ good z (2*x+1)) : good d x := by
    have hn : ht x ≤ H := hd ▸ le_self_add
    unfold good
    by_cases hm : 0 < m x
    · rcases cut x ⟨hx,hm⟩ hn with hw | ⟨lt,hs⟩
      · rw [← support_scale ha hab hd] at hw
        exact le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((h H).2.1 x hx hn).2 zero_le) zero_le) hw
      · obtain ⟨z,hz⟩ := exists_add_of_le (succ_le.mpr lt)
        have eq : d = z+1 := by
          apply add_left_cancel (a := ht x)
          rw [hd, hz]
          ring
        obtain ⟨hl,hr⟩ := ih z eq
        rw [eq]
        exact (support_merge ((h H).2.2 x hx lt) hl hr).trans hs
    · rw [le_antisymm (not_lt.mp hm) zero_le, mul_zero, zero_mul]
      exact zero_le
  have bounds (d : M) : ∀ x ≤ E (H+1), 0 < x → ht x + d = H → good d x := by
    refine ind (P := fun i => ∀ x ≤ E (H+1), 0 < x → ht x + i = H → good i x)
      (by unfold good; internal) ?_ ?_ d
    · intro x _ hx hd
      apply step _ _ hx hd
      intro z hz
      exact ((lt_of_le_of_lt zero_le (lt_succ.mpr (le_refl z))).ne hz).elim
    · intro i ih x _ hx hd
      apply step _ _ hx hd
      intro z hz
      have e : i = z := add_right_cancel hz
      subst z
      have child (y : M) (hy : 0 < y) (he : ht y = ht x + 1) : good i y := by
        have hyi : ht y + i = H := by rw [he, add_assoc, add_comm 1 i, hd]
        have hn : ht y ≤ H := hyi ▸ le_self_add
        exact ih y (((ht_iff hy).mp rfl).2.le.trans
          (E_mono.monotone (add_le_add_left hn 1))) hy hyi
      exact ⟨child _ (mul_pos zero_lt_two hx) (ht_left hx),
        child _ ((mul_pos zero_lt_two hx).trans_le le_self_add) (ht_right hx)⟩
  have hh : 1 ≤ E (H+1) := by simpa using (succ_le.mpr (E_pos (H+1)))
  have root := bounds H 1 hh zero_lt_one (by simp)
  have hg : grid (k+1) H - (k+1) = (2*H+1)+1 := tsub_eq_of_eq_add (by unfold grid; ring)
  unfold good at root
  rw [(h H).1] at root
  rw [hg, E_succ, E_succ, ← mul_assoc]
  exact root

end Positive_Trees.RCA
