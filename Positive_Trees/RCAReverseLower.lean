module

public import Positive_Trees.RCAReverseLevel
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

variable {H G c : M}

private def Lower (a b k G c : M) (u : M → M) (n : M) :=
  All n fun x =>
  (u x = full → W a b G n ≤ get c x) ∧
  (∀ i ≤ n, u x = spine i → W a b G n ≤ 2 * get c x) ∧
  (∀ i ≤ n, u x = fork i → W a b G n ≤ 2 * get c x) ∧
  (u x = start → Before a b k n → Goal a b k G n ≤ get c x) ∧
  All n fun y => ∀ i ≤ n, ∀ t ≤ n, u x = lo i t → u y = hi i t →
    W a b G n ≤ get c x + get c y

private theorem lower (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (hg : ceil a b H ≤ G)
    (cut : ∀ x, Tr u x → ht x ≤ H → W a b G (ht x) ≤ get c x ∨
      (ht x < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x)) :
    Lower a b k G c u 0 := by
  have du := lab.code
  refine back (H := H) _ (by unfold Lower All At Goal Before W spine fork full start lo hi; internal)
    ?_ 0 zero_le
  intro n hn ih x _ hx
  have rule (y) (hy : At n y) (ne : u y ≠ dead) :
      W a b G n ≤ get c y ∨ n < H ∧ get c (2*y) + get c (2*y+1) ≤ get c y := by
    simpa only [hy.eq] using cut y ⟨hy.pos,ne⟩ (hy.eq.trans_le hn)
  have next (lt : n < H) := (weight_mono hab (succ_le.mpr lt)).trans hg
  have half (w z : M) (h : w ≤ z) : w ≤ 2*z := h.trans (by rw [two_mul]; exact le_self_add)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    rcases rule _ hx (by rw [h]; norm_num [full,dead,pair_inj]) with le|⟨lt,sum⟩
    · exact le
    apply le_trans _ sum
    have l := hx.l.use (ih lt)
    rcases weight_step hab n with flat | inc
    · have hl := (hx.idle lab flat (by rw [h]; norm_num [full,start,pair_inj])).1
      have eq : W a b G n = W a b G (n+1) := by unfold W; rw [flat]
      exact eq.trans_le ((l.1 (hl.trans h)).trans le_self_add)
    obtain ⟨eq,eq'⟩ := lab.full_step hx.pos h (hx.rise inc)
    rw [W_step inc (next lt)]
    exact add_le_add (l.1 eq) ((hx.r.use (ih lt)).1 eq')
  · intro i hi h
    rcases rule _ hx (by rw [h]; norm_num [spine,dead,pair_inj]) with le|⟨lt,sum⟩
    · exact half _ _ le
    apply le_trans _ (mul_le_mul_of_nonneg_left sum zero_le)
    have l := hx.l.use (ih lt)
    rcases weight_step hab n with flat | inc
    · have hl := (hx.idle lab flat (by rw [h]; norm_num [spine,start,pair_inj])).1
      have eq : W a b G n = W a b G (n+1) := by unfold W; rw [flat]
      rw [mul_add]
      exact eq.trans_le ((l.2.1 i (hi.trans le_self_add) (hl.trans h)).trans le_self_add)
    obtain ⟨eq,eq'⟩ := lab.spine_step hx.pos h (hx.rise inc)
    rw [W_step inc (next lt), mul_add]
    exact add_le_add (l.2.1 _ (add_le_add_left hi _) eq)
      ((hx.r.use (ih lt)).2.2.1 _ (hi.trans le_self_add) eq')
  · intro i hi h
    rcases rule _ hx (by rw [h]; norm_num [fork,dead,pair_inj]) with le|⟨lt,sum⟩
    · exact half _ _ le
    apply le_trans _ (mul_le_mul_of_nonneg_left sum zero_le)
    have l := hx.l.use (ih lt)
    rcases weight_step hab n with flat | inc
    · have hl := (hx.idle lab flat (by rw [h]; norm_num [fork,start,pair_inj])).1
      have eq : W a b G n = W a b G (n+1) := by unfold W; rw [flat]
      rw [mul_add]
      exact eq.trans_le ((l.2.2.1 i (hi.trans le_self_add) (hl.trans h)).trans le_self_add)
    obtain ⟨eq,eq'⟩ := lab.fork_step hx.pos h (hx.rise inc)
    rw [W_step inc (next lt), ← two_mul]
    exact mul_le_mul_of_nonneg_left
      (hx.r.use l.2.2.2.2 i (hi.trans le_self_add) _ zero_le eq eq') zero_le
  · intro h hb
    rcases rule _ hx (by rw [h]; norm_num [start,dead,pair_inj]) with le|⟨lt,sum⟩
    · exact hb.bound.trans le
    apply le_trans _ sum
    have l := hx.l.use (ih lt)
    have r := hx.r.use (ih lt)
    by_cases ready_n : ready a b k n
    · obtain ⟨eq,eq'⟩ := lab.first hx.pos h (by rwa [hx.eq])
      rw [hb.first hab ready_n G]
      apply le_of_mul_le_mul_left _ zero_lt_two
      rw [two_mul (W _ _ _ _), mul_add]
      exact add_le_add (l.2.1 _ le_add_self eq) (r.2.2.1 _ zero_le eq')
    obtain ⟨eq,eq'⟩ := lab.wait hx.pos h (by rwa [hx.eq])
    obtain ⟨hb',goal⟩ := (hb.wait hab ready_n G).resolve_right fun h' => h'.2.not_ge (next lt)
    rw [goal]
    apply add_le_add (l.2.2.2.1 eq hb')
    split <;> first | exact zero_le | exact r.1 (by simpa [‹k = 0›] using eq')
  · intro y _ hy i h_i t ht ex ey
    rcases rule _ hx (by rw [ex]; norm_num [lo,dead,pair_inj]) with le|⟨lt,sx⟩
    · exact le.trans le_self_add
    rcases rule _ hy (by rw [ey]; norm_num [hi,dead,pair_inj]) with le|⟨_,sy⟩
    · exact le.trans le_add_self
    apply le_trans _ (add_le_add sx sy)
    rw [add_add_add_comm]
    have l := hy.l.use (hx.l.use (ih lt)).2.2.2.2 i (h_i.trans le_self_add)
    rcases weight_step hab n with flat | inc
    · have hl := (hx.idle lab flat (by rw [ex]; norm_num [lo,start,pair_inj])).1
      have hr := (hy.idle lab flat (by rw [ey]; norm_num [hi,start,pair_inj])).1
      have eq : W a b G n = W a b G (n+1) := by unfold W; rw [flat]
      exact eq.trans_le ((l _ (ht.trans le_self_add) (hl.trans ex) (hr.trans ey)).trans le_self_add)
    obtain ⟨xl,xr⟩ := lab.lo_step hx.pos ex (hx.rise inc)
    obtain ⟨yl,yr⟩ := lab.hi_step hy.pos ey (hy.rise inc)
    rw [W_step inc (next lt)]
    apply add_le_add (l _ (add_le_add_left ht _) xl yl)
    by_cases yes : seen P i t
    · exact ((hy.r.use (ih lt)).1 (by simpa [yes] using yr)).trans le_add_self
    exact ((hx.r.use (ih lt)).1 (by simpa [yes] using xr)).trans le_self_add

theorem Lab.bound (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b) : Bound (Tr u) a b k := by
  intro H d cut
  have hg : ceil a b H ≤ grid k H := by
    unfold grid
    rw [two_mul]
    exact (weight_le hab H).trans ((le_self_add.trans le_add_self).trans le_self_add)
  have before : Before a b k 0 := by
    unfold Before
    rw [weight_zero hab]
    exact (eq_or_lt_of_le zero_le).imp Eq.symm id
  have h := (at_one.use (lower (c := d) lab hab hg cut)).2.2.2.1 lab.root before
  by_cases hz : k = 0 <;> simpa [Goal,hz,W,weight_zero hab] using h

end Positive_Trees.RCA.Reverse
