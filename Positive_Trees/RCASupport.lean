module

public import Positive_Trees.RCABase
import Mathlib.Tactic.NormNum

public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M] {T : M → Prop} {a b k mass : M} {m : M → M}

private theorem cap_small (ha : 1 ≤ a) (hab : a ≤ b) (n t : M)
    (ht : t = b * (grid k n + 1)) : cap a b k (n+t) < E (2*t) := by
  have hb := zero_lt_one.trans_le (ha.trans hab)
  have hl : b * grid k n < t := by
    rw [ht]
    exact mul_lt_mul_of_pos_left (lt_succ.mpr le_rfl) hb
  have hceil : grid k n < ceil a b (n+t) := by
    apply lt_of_not_ge
    intro h
    have he : t ≤ a * (n+t) := le_add_self.trans (le_mul_of_one_le_left zero_le ha)
    exact (hl.trans_le he).not_ge ((ceil_le hb).mp h)
  have hg : grid k (n+t) = grid k n + 2*t := by unfold grid; ring
  apply E_mono
  rw [hg]
  rcases le_total (ceil a b (n+t)) (grid k n + 2*t) with h|h
  · exact (tsub_lt_iff_left h).mpr (add_lt_add_left hceil _)
  · rw [tsub_eq_zero_of_le h]
    exact mul_pos zero_lt_two (zero_le.trans_lt hl)

private theorem mass_step (t : M) : E (2*(t+1)) = 4*E (2*t) := by
  have h2 : E (2 : M) = 4 := by
    rw [← one_add_one_eq_two, E_succ, E_one]
    norm_num
  rw [mul_add, mul_one, E_add, h2, mul_comm]

private theorem child_in_cone {x y t z : M} (hlo : x*E t ≤ y) (hup : y < (x+1)*E t)
    (hz : z = 2*y ∨ z = 2*y+1) : x*E (t+1) ≤ z ∧ z < (x+1)*E (t+1) := by
  rw [E_succ, mul_left_comm x, mul_left_comm (x+1)]
  have hl : 2*(x*E t) ≤ 2*y := mul_le_mul_of_nonneg_left hlo zero_le
  have hu : 2*y+1 < 2*((x+1)*E t) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (succ_le.mpr hup) zero_le)
    rw [mul_add, mul_one]
    exact add_lt_add_right one_lt_two _
  rcases hz with rfl|rfl
  · exact ⟨hl,le_self_add.trans_lt hu⟩
  · exact ⟨hl.trans le_self_add,hu⟩

private theorem conservation (h : ∀ H, TrialAt T a b k mass H m) {x : M} (hx : 0 < x) :
    m (2*x) + m (2*x+1) = 4*m x :=
  (h (ht x+1)).2.2 x hx (lt_succ.mpr le_rfl)

private theorem splitting (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, TrialAt T a b k mass H m) {x : M} (hx : 0 < x) (hm : 0 < m x) :
    ∃ y, Desc x y ∧ (0 < 2*y ∧ 0 < m (2*y)) ∧ (0 < 2*y+1 ∧ 0 < m (2*y+1)) := by
  by_contra bad
  have hx1 : 1 ≤ x := by simpa using succ_le.mpr hx
  have along : ∀ t, ∃ y < (x+1)*E t, x*E t ≤ y ∧ ht y = ht x + t ∧ E (2*t) ≤ m y := by
    apply ind
    · internal
    · exact ⟨x, by simp, by simp, by simp, by simpa using succ_le.mpr hm⟩
    intro t ih
    obtain ⟨y,hu,hl,he,hv⟩ := ih
    have ty := (lt_E t).trans_le ((le_mul_of_one_le_left zero_le hx1).trans hl)
    have hy : 0 < y := zero_le.trans_lt ty
    have h2 : 0 < 2*y := mul_pos zero_lt_two hy
    have child : ∃ z, (z = 2*y ∨ z = 2*y+1) ∧ m z = 4*m y := by
      have law := conservation h hy
      by_cases hp : 0 < m (2*y)
      · have hz : m (2*y+1) = 0 := by
          apply le_antisymm _ zero_le
          exact not_lt.mp fun hr =>
            bad ⟨y,⟨t,ty.le,hl,hu⟩,⟨h2,hp⟩,h2.trans_le le_self_add,hr⟩
        exact ⟨2*y,.inl rfl,by simpa [hz] using law⟩
      · have hz := le_antisymm (not_lt.mp hp) zero_le
        exact ⟨2*y+1,.inr rfl,by simpa [hz] using law⟩
    obtain ⟨z,hz,hmz⟩ := child
    obtain ⟨hl',hu'⟩ := child_in_cone hl hu hz
    refine ⟨z,hu',hl',?_,?_⟩
    · rw [← add_assoc, ← he]
      rcases hz with rfl|rfl
      · exact ht_left hy
      · exact ht_right hy
    · rw [hmz,mass_step]
      exact mul_le_mul_of_nonneg_left hv zero_le
  let t := b*(grid k (ht x)+1)
  obtain ⟨y,_,hl,he,hv⟩ := along t
  have hy := (mul_pos hx (E_pos t)).trans_le hl
  have bound := ((h (ht y)).2.1 y hy le_rfl).2
  rw [he] at bound
  exact (cap_small ha hab (ht x) t rfl).not_ge (hv.trans bound)

theorem flow_perfect_at (hp : 0 < mass) (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, TrialAt T a b k mass H m) : Perfect (fun x => 0 < x ∧ 0 < m x) := by
  refine ⟨⟨fun _ hx => hx.1,?_⟩, ⟨zero_lt_one,by rw [(h 0).1]; exact hp⟩,
    ?_, fun _ hx => splitting fm ha hab h hx.1 hx.2⟩
  · intro x hc hx
    refine ⟨hx,?_⟩
    have pos : 0 < m (2*x) + m (2*x+1) :=
      hc.elim (fun a => a.2.trans_le le_self_add) (fun a => a.2.trans_le le_add_self)
    rw [conservation h hx] at pos
    by_contra! hz
    rw [le_antisymm hz zero_le, mul_zero] at pos
    exact lt_irrefl _ pos
  · intro x hx
    have h2 : 0 < 2*x := mul_pos zero_lt_two hx.1
    have pos : 0 < m (2*x) + m (2*x+1) := by
      rw [conservation h hx.1]
      exact mul_pos (by norm_num) hx.2
    by_cases hp : 0 < m (2*x)
    · exact Or.inl ⟨h2,hp⟩
    rw [le_antisymm (not_lt.mp hp) zero_le, zero_add] at pos
    exact Or.inr ⟨h2.trans_le le_self_add,pos⟩

/-- Positive coefficients of a conserved flow satisfying all finite tests
form a perfect tree. -/
theorem flow_perfect (fm : F m) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ H, Trial T a b k H m) : Perfect (fun x => 0 < x ∧ 0 < m x) :=
  flow_perfect_at zero_lt_two fm ha hab h

end Positive_Trees.RCA
