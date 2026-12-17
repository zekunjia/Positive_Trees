module

public import Positive_Trees.RCABase
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M] {T : M → Prop} {a b k p H c : M}

def units (p : M) := 4 * E p - 2

theorem units_add_two (p : M) : units p + 2 = 4 * E p := by
  apply tsub_add_cancel_of_le
  exact (show (2 : M) ≤ 4 by norm_num).trans
    (le_mul_of_one_le_right zero_le (by simpa using succ_le.mpr (E_pos p)))

@[simp] theorem units_zero : units (0 : M) = 2 := by
  have h := units_add_two (0 : M)
  rw [E_zero, mul_one, show (4 : M) = 2+2 by norm_num] at h
  exact add_right_cancel h

theorem units_pos (p : M) : 0 < units p := by
  apply lt_of_lt_of_le zero_lt_two
  rw [← units_zero]
  unfold units
  exact tsub_le_tsub_right (mul_le_mul_of_nonneg_left (E_mono.monotone zero_le) zero_le) _

def Certificate (T : M → Prop) (a b k H c : M) : Prop :=
  ∀ x, T x → ht x ≤ H →
    E (grid k H - ceil a b (ht x)) ≤ get c x ∨
    (ht x < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x)

theorem scaled_weight (ha : 1 ≤ a) (hab : a ≤ b) {n : M} (hn : n ≤ H) (p k : M) :
    E (grid (k+p) H - ceil a b n) = E (grid k H - ceil a b n) * E p := by
  have hc : ceil a b n ≤ grid k H := by
    apply (ceil_le (zero_lt_one.trans_le (ha.trans hab))).mpr
    apply (mul_le_mul_of_nonneg_right hab zero_le).trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    unfold grid
    rw [two_mul]
    exact hn.trans ((le_self_add.trans le_add_self).trans le_self_add)
  rw [← E_add, tsub_add_eq_add_tsub hc, show grid (k+p) H = grid k H + p by unfold grid; ring]

private theorem lookup (hm : M → M) (hf : F hm) (H : M) :
    ∃ d, ∀ x, 0 < x → ht x ≤ H → get d x = hm x := by
  obtain ⟨d,hd⟩ := tab hf (E (H+1))
  refine ⟨d, fun x hx hn => hd _ ?_⟩
  exact ((ht_iff hx).mp rfl).2.trans_le (E_mono.monotone (add_le_add_left hn 1))

theorem scale_up (tr : Tree T) (ha : 1 ≤ a) (hab : a ≤ b) (p : M)
    (h : Certificate T a b k H c) :
    ∃ d, Certificate T a b (k+p) H d ∧ get d 1 = get c 1 * E p := by
  obtain ⟨d,hd⟩ := lookup (fun x => get c x * E p) (by internal) H
  refine ⟨d, ?_, hd 1 zero_lt_one (by simp)⟩
  intro x hx hn
  have xp := tr.1 x hx
  rw [hd x xp hn, scaled_weight ha hab hn]
  rcases h x hx hn with hw|⟨lt,hs⟩
  · exact Or.inl (mul_le_mul_of_nonneg_right hw zero_le)
  have yp := mul_pos zero_lt_two xp
  refine Or.inr ⟨lt, ?_⟩
  rw [hd _ yp (by rw [ht_left xp]; exact succ_le.mpr lt),
    hd _ (yp.trans_le le_self_add) (by rw [ht_right xp]; exact succ_le.mpr lt), ← add_mul]
  exact mul_le_mul_of_nonneg_right hs zero_le

theorem scale_down (tr : Tree T) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : Certificate T a b (k+p) H c) :
    ∃ d, Certificate T a b k H d ∧ get d 1 = get c 1 / E p := by
  obtain ⟨d,hd⟩ := lookup (fun x => get c x / E p) (by internal) H
  refine ⟨d, ?_, hd 1 zero_lt_one (by simp)⟩
  intro x hx hn
  have xp := tr.1 x hx
  rw [hd x xp hn]
  rcases h x hx hn with hw|⟨lt,hs⟩
  · rw [scaled_weight ha hab hn] at hw
    exact Or.inl ((le_div_iff_mul_le (E_pos _)).mpr hw)
  have yp := mul_pos zero_lt_two xp
  refine Or.inr ⟨lt, ?_⟩
  rw [hd _ yp (by rw [ht_left xp]; exact succ_le.mpr lt),
    hd _ (yp.trans_le le_self_add) (by rw [ht_right xp]; exact succ_le.mpr lt),
    le_div_iff_mul_le (E_pos _), add_mul]
  exact (add_le_add ((le_div_iff_mul_le (E_pos _)).mp le_rfl)
    ((le_div_iff_mul_le (E_pos _)).mp le_rfl)).trans hs

theorem grid_root (k H : M) : E (grid k H - k) = 4 * E (2*H) := by
  have h2 : E (2 : M) = 4 := by
    rw [← one_add_one_eq_two, E_succ, E_one]
    norm_num
  rw [show grid k H - k = 2 + 2*H from tsub_eq_of_eq_add (by unfold grid; ring), E_add, h2]

end Positive_Trees.RCA
