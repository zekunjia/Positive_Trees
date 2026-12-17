module

public import Positive_Trees.RCAPreservation

public section

namespace Positive_Trees.RCA

section
variable {M : Type} [Model M] {a x y : M}

private theorem root_desc (hy : 0 < y) : Desc 1 y := by
  obtain ⟨lo,hi⟩ := (ht_iff hy).mp rfl
  refine ⟨ht y, ((lt_E _).trans_le lo).le, by simpa using lo, ?_⟩
  rw [one_add_one_eq_two, ← E_succ]
  exact hi

private theorem lower_desc (hx : 0 < x) (ne : x ≠ y) (hy : 0 < y) (hd : Desc x y) :
    ht x < ht y ∧ (Desc (2*x) y ∨ Desc (2*x+1) y) := by
  obtain ⟨t,hle,lo,hi⟩ := hd
  have tp : 0 < t := by
    by_contra hn
    rw [le_antisymm (not_lt.mp hn) zero_le, E_zero, mul_one] at lo hi
    exact ne (le_antisymm lo (lt_succ.mp hi))
  obtain ⟨d,rfl⟩ := exists_add_of_le (show 1 ≤ t by simpa using succ_le.mpr tp)
  rw [add_comm 1 d, E_succ, ← mul_assoc] at lo hi
  rw [mul_comm x] at lo
  have yd : d ≤ y := le_add_self.trans hle
  constructor
  · have h : E (ht x + 1) ≤ y := by
      rw [E_succ]
      refine (mul_le_mul_of_nonneg_left ((ht_iff hx).mp rfl).1 zero_le).trans ?_
      exact (le_mul_of_one_le_right zero_le (by simpa using succ_le.mpr (E_pos d))).trans lo
    apply succ_le.mp
    exact lt_succ.mp (E_mono.lt_iff_lt.mp (h.trans_lt ((ht_iff hy).mp rfl).2))
  · rcases lt_or_ge y ((2*x+1)*E d) with hl|hr
    · exact Or.inl ⟨d,yd,lo,hl⟩
    · rw [show (x+1)*2 = 2*x+1+1 by ring] at hi
      exact Or.inr ⟨d,yd,hr,hi⟩

private theorem self_ceil (ha : 1 ≤ a) (n : M) : ceil a a n = n := by
  have ap := zero_lt_one.trans_le ha
  exact le_antisymm ((ceil_le ap).mpr le_rfl)
    (le_of_mul_le_mul_left ((ceil_le ap).mp le_rfl) ap)

private theorem full_of_bound {T : M → Prop} (ha : 1 ≤ a) (tr : Tree T)
    (hb : Bound T a a 0) (hy : 0 < y) : T y := by
  classical
  by_contra no
  let H := ht y
  let w (n : M) := E (grid 0 H - n)
  let score (x : M) := if Desc x y then w (ht x) - 1 else w (ht x)
  obtain ⟨c,hc⟩ := tab (f := score) (by unfold score Desc w grid; internal) (E (H+1))
  have lookup (x : M) (hx : 0 < x) (h : ht x ≤ H) : get c x = score x :=
    hc _ (((ht_iff hx).mp rfl).2.trans_le (E_mono.monotone (add_le_add_left h 1)))
  have upper (x : M) : score x ≤ w (ht x) := by
    unfold score
    split
    · exact tsub_le_self
    exact le_rfl
  have lower (x : M) (hd : Desc x y) : score x < w (ht x) := by
    unfold score
    rw [ite_eq_left hd]
    exact tsub_lt_self (E_pos _) zero_lt_one
  apply (lower 1 (root_desc hy)).not_ge
  rw [← lookup 1 zero_lt_one (by simp)]
  unfold w
  rw [ht_one]
  apply hb H
  intro x tx hn
  have hx := tr.1 x tx
  rw [lookup x hx hn, self_ceil ha]
  by_cases hd : Desc x y
  · have ne : x ≠ y := fun he => no (he ▸ tx)
    obtain ⟨lt,child⟩ := lower_desc hx ne hy hd
    have lh := succ_le.mpr lt
    have xp := mul_pos zero_lt_two hx
    refine Or.inr ⟨lt, ?_⟩
    rw [lookup _ xp (by rw [ht_left hx]; exact lh),
      lookup _ (xp.trans_le le_self_add) (by rw [ht_right hx]; exact lh)]
    have smaller : score (2*x) + score (2*x+1) < w (ht (2*x)) + w (ht (2*x+1)) := by
      rcases child with hl|hr
      · exact add_lt_add_of_lt_of_le (lower _ hl) (upper _)
      · exact add_lt_add_of_le_of_lt (upper _) (lower _ hr)
    have sc : grid 0 H - ht x = grid 0 H - (ht x+1) + 1 := by
      apply tsub_eq_of_eq_add
      rw [add_assoc, add_comm 1, tsub_add_cancel_of_le]
      unfold grid
      rw [two_mul]
      exact lh.trans ((le_self_add.trans le_add_self).trans le_self_add)
    rw [ht_left hx, ht_right hx, ← two_mul] at smaller
    change score (2*x) + score (2*x+1) < 2 * E (grid 0 H - (ht x+1)) at smaller
    rw [← E_succ, ← sc] at smaller
    change score (2*x) + score (2*x+1) ≤ if Desc x y then w (ht x) - 1 else w (ht x)
    have hp : 1 ≤ w (ht x) := by simpa using succ_le.mpr (E_pos (grid 0 H - ht x))
    rw [ite_eq_left hd, le_tsub_iff_right hp]
    exact succ_le.mpr smaller
  · left
    unfold score
    rw [ite_eq_right hd]

end

/-- Every binary tree with exponent one and bound one contains every word. -/
theorem full_of_cutTest {M : Type} [Arithmetic M] {S : Set (Set M)}
    (r : ModelsRCA0 S) {a : M} (ha : 1 ≤ a) {T : M → Prop}
    (dt : Coded S T) (tr : Tree T) (hb : CutTest S T a a 0) :
    ∀ x, 0 < x → T x := by
  let _ : Model M := r.model
  exact fun _ => full_of_bound ha tr ((cutTest_iff r dt tr).mp hb)

theorem exact_full {M : Type} [Arithmetic M] {S : Set (Set M)}
    (r : ModelsRCA0 S) {a : M} (ha : 1 ≤ a) : ExactAt S a a 0 := by
  let _ : Model M := r.model
  intro T dt tr hb
  have full := full_of_cutTest r ha dt tr hb
  refine ⟨T,dt,fun _ h => h, ⟨tr, full 1 zero_lt_one, ?_, ?_⟩,hb⟩
  · exact fun x hx => Or.inl (full _ (mul_pos zero_lt_two (tr.1 x hx)))
  intro x hx
  have xp := mul_pos zero_lt_two (tr.1 x hx)
  exact ⟨x,⟨0,zero_le,by simp,by simp⟩,full _ xp,full _ (xp.trans_le le_self_add)⟩

end Positive_Trees.RCA
