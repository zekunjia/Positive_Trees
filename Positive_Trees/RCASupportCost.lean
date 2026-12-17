module

public import Positive_Trees.RCASlackScale
public import Positive_Trees.RCASupport
import Mathlib.Tactic.NormNum

public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M] {T : M → Prop} {a b k : M} {m : M → M}

private theorem support_scale {d n H : M} (ha : 1 ≤ a) (hab : a ≤ b) (hd : n + d = H) :
    cap a b k n * E (2*d) = E (grid k H - ceil a b n) := by
  have hceil : ceil a b n ≤ grid k n := by
    apply (ceil_le (zero_lt_one.trans_le (ha.trans hab))).mpr
    apply (mul_le_mul_of_nonneg_right hab zero_le).trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    unfold grid
    rw [two_mul]
    exact le_trans (le_trans le_self_add le_add_self) le_self_add
  have hg : grid k H = grid k n + 2*d := by rw [← hd]; unfold grid; ring
  unfold cap
  rw [← E_add, tsub_add_eq_add_tsub hceil, hg]

private theorem support_merge {p l r c₁ c₂ d : M} (eq : l + r = 4*p)
    (hl : l * E (2*d) ≤ c₁) (hr : r * E (2*d) ≤ c₂) :
    p * E (2*(d+1)) ≤ c₁ + c₂ := by
  apply le_trans _ (add_le_add hl hr)
  rw [← add_mul, eq, mul_add, mul_one, E_add]
  have h2 : E (2 : M) = 4 := by
    rw [← one_add_one_eq_two, E_succ, E_one]
    norm_num
  rw [h2]
  exact le_of_eq (by ring)

theorem flow_cost {mass H c : M} (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, TrialAt T a b k mass H m)
    (cut : Certificate (fun x => 0 < x ∧ 0 < m x) a b k H c) :
    mass * E (2*H) ≤ get c 1 := by
  let good (d x : M) := m x * E (2*d) ≤ get c x
  have step (d x : M) (hx : 0 < x) (hd : ht x + d = H)
      (ih : ∀ z, d = z+1 → good z (2*x) ∧ good z (2*x+1)) : good d x := by
    have hn : ht x ≤ H := hd ▸ le_self_add
    unfold good
    by_cases hm : 0 < m x
    · rcases cut x ⟨hx,hm⟩ hn with hw | ⟨lt,hs⟩
      · rw [← support_scale ha hab hd] at hw
        exact le_trans (mul_le_mul_of_nonneg_right
          ((h H).2.1 x hx hn).2 zero_le) hw
      · obtain ⟨z,hz⟩ := exists_add_of_le (succ_le.mpr lt)
        have eq : d = z+1 := by
          apply add_left_cancel (a := ht x)
          rw [hd, hz]
          ring
        obtain ⟨hl,hr⟩ := ih z eq
        rw [eq]
        exact (support_merge ((h H).2.2 x hx lt) hl hr).trans hs
    · rw [le_antisymm (not_lt.mp hm) zero_le, zero_mul]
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
  unfold good at root
  rwa [(h H).1] at root

/-- The support of an internal flow retains the exponent and half the cut bound. -/
theorem flow_bound (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, Trial T a b k H m) : Bound (fun x => 0 < x ∧ 0 < m x) a b (k+1) := by
  intro H c cut
  have tr := (flow_perfect fm ha hab h).1
  obtain ⟨d,hd,hr⟩ := scale_down (k := k) (p := 1) (c := c) (H := H) tr ha hab cut
  have root := flow_cost fm ha hab h hd
  rw [hr, le_div_iff_mul_le (E_pos _), E_one] at root
  rw [grid_root, show 4 * E (2*H) = 2 * E (2*H) * 2 by ring]
  exact root

end Positive_Trees.RCA
