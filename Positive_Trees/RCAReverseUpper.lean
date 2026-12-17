module

public import Positive_Trees.RCAReverseCount
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

variable {H c : M}

def runSize (d : M) : M := if d = 0 then 1 else E (d-1)+d

def forkSize (d : M) : M := if d = 0 then 1 else E (d-1)+1

theorem run_succ (d : M) : runSize (d+1) = E d + (d+1) := by
  simp [runSize,(lt_of_le_of_lt zero_le (lt_succ.mpr (le_refl d))).ne']

theorem fork_succ (d : M) : forkSize (d+1) = E d + 1 := by
  simp [forkSize,(lt_of_le_of_lt zero_le (lt_succ.mpr (le_refl d))).ne']

theorem run_fork (d : M) : runSize d + forkSize d = E d + (d+1) := by
  rcases (zero_le (a := d)).eq_or_lt with eq|lt
  · rw [← eq]; simp [runSize,forkSize]
  obtain ⟨z,hz⟩ := exists_add_of_le (show 1 ≤ d by simpa using succ_le.mpr lt)
  rw [add_comm] at hz
  rw [hz,run_succ,fork_succ,E_succ]
  ring

private def Upper (a b k G c : M) (u : M → M) (n : M) :=
  All n fun x =>
  (u x = full → get c x = W a b G n) ∧
  (∀ i ≤ n, u x = spine i → get c x = runSize (G-ceil a b n)) ∧
  (∀ i ≤ n, u x = fork i → get c x = forkSize (G-ceil a b n)) ∧
  (u x = start → Before a b k n →
    (k = 0 → get c x ≤ W a b G n + (G+1)) ∧
    (k ≠ 0 → get c x = E (G-k) + ((G-k)+1))) ∧
  All n fun y => ∀ i ≤ n, ∀ t ≤ n, u x = lo i t → u y = hi i t →
    get c x + get c y = W a b G n + 1

set_option maxHeartbeats 800000 in
private theorem upper (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (ct : Counts (Tr u) H c) (hk : k ≤ ceil a b H) :
    ∀ n ≤ H, Upper a b k (ceil a b H) c u n := by
  have du := lab.code
  refine back (H := H) (Upper a b k (ceil a b H) c u)
    (by unfold Upper All At Before W spine fork full start lo hi runSize forkSize; internal) ?_
  intro n hn ih x _ hx
  have first (eq : n = H) (z) (hz : At n z) (ne : u z ≠ dead) : get c z = 1 :=
    ct.tip z hz.pos (hz.eq.trans eq) ⟨hz.pos,ne⟩
  rcases hn.eq_or_lt with eq | lt
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro e
      rw [first eq x hx (by rw [e]; norm_num [full,dead,pair_inj])]
      simp [W,eq]
    · intro i _ e
      rw [first eq x hx (by rw [e]; norm_num [spine,dead,pair_inj])]
      simp [runSize,eq]
    · intro i _ e
      rw [first eq x hx (by rw [e]; norm_num [fork,dead,pair_inj])]
      simp [forkSize,eq]
    · intro e hb
      constructor
      · intro _
        rw [first eq x hx (by rw [e]; norm_num [start,dead,pair_inj])]
        simp [W,eq]
      intro nz
      exact ((hb.resolve_left nz).not_ge (by rwa [eq])).elim
    · intro y _ hy i _ t _ e f
      rw [first eq x hx (by rw [e]; norm_num [lo,dead,pair_inj]),
        first eq y hy (by rw [f]; norm_num [hi,dead,pair_inj])]
      simp [W,eq]
  have hl := hx.l.use (ih lt)
  have hr := hx.r.use (ih lt)
  have off (y) (hy : At (n+1) y) (eq : u y = dead) : get c y = 0 :=
    ct.off _ hy.pos (hy.eq.trans_le (succ_le.mpr lt)) fun h => h.2 eq
  have extra (inc : ceil a b (n+1) = ceil a b n + 1) :
      ceil a b H - ceil a b n = (ceil a b H - ceil a b (n+1)) + 1 := by
    have h := weight_mono hab (succ_le.mpr lt)
    rw [tsub_add_eq_add_tsub h, inc, add_tsub_add_eq_tsub_right]
  have idle (flat : ceil a b (n+1) = ceil a b n) (y) (hy : At n y) (ne : u y ≠ start) :
      u (2*y) = u y ∧ get c y = get c (2*y) := by
    obtain ⟨l,r⟩ := hy.idle lab flat ne
    exact ⟨l, by rw [ct.add _ hy.pos (hy.eq.trans_lt lt),off _ hy.r r,add_zero]⟩
  have add := ct.add _ hx.pos (hx.eq.trans_lt lt)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    rcases weight_step hab n with flat | inc
    · obtain ⟨l,s⟩ := idle flat x hx (by rw [e]; norm_num [full,start,pair_inj])
      rw [s,hl.1 (l.trans e)]
      unfold W
      rw [flat]
    obtain ⟨l,r⟩ := lab.full_step hx.pos e (hx.rise inc)
    rw [add,hl.1 l,hr.1 r,W_step inc (weight_mono hab (succ_le.mpr lt))]
  · intro i hi e
    rcases weight_step hab n with flat | inc
    · obtain ⟨l,s⟩ := idle flat x hx (by rw [e]; norm_num [spine,start,pair_inj])
      rw [s,hl.2.1 _ (hi.trans le_self_add) (l.trans e),flat]
    obtain ⟨l,r⟩ := lab.spine_step hx.pos e (hx.rise inc)
    rw [add,hl.2.1 _ (add_le_add_left hi _) l,hr.2.2.1 _ (hi.trans le_self_add) r,
      extra inc,run_succ,run_fork]
  · intro i hi e
    rcases weight_step hab n with flat | inc
    · obtain ⟨l,s⟩ := idle flat x hx (by rw [e]; norm_num [fork,start,pair_inj])
      rw [s,hl.2.2.1 _ (hi.trans le_self_add) (l.trans e),flat]
    obtain ⟨l,r⟩ := lab.fork_step hx.pos e (hx.rise inc)
    rw [add,hx.r.use hl.2.2.2.2 _ (hi.trans le_self_add) _ zero_le l r,
      extra inc,fork_succ]
    rfl
  · intro e hb
    rw [add]
    by_cases ready_n : ready a b k n
    · obtain ⟨l,r⟩ := lab.first hx.pos e (by rwa [hx.eq])
      rw [hl.2.1 _ le_add_self l,hr.2.2.1 _ zero_le r,run_fork]
      constructor
      · intro z
        have eq := hb.first hab ready_n (ceil a b H)
        unfold Goal at eq
        rw [ite_eq_left z] at eq
        rw [eq]
        exact add_le_add le_rfl (add_le_add_left tsub_le_self _)
      intro nz
      have eq : ceil a b (n+1) = k := by
        have le := ((ready_n.resolve_left fun h => nz h.1)).2
        have lt' := hb.resolve_left nz
        rcases weight_step hab n with f | g
        · exact (lt'.not_ge (le.trans_eq f)).elim
        exact le_antisymm (g.trans_le (succ_le.mpr lt')) le
      rw [eq]
    obtain ⟨l,r⟩ := lab.wait hx.pos e (by rwa [hx.eq])
    obtain ⟨hb',goal⟩ := (hb.wait hab ready_n (ceil a b H)).resolve_right fun h' =>
      h'.2.not_ge (weight_mono hab (succ_le.mpr lt))
    have start_l := hl.2.2.2.1 l hb'
    constructor
    · intro z
      rw [ite_eq_left z] at r
      unfold Goal at goal
      rw [ite_eq_left z,ite_eq_left z,ite_eq_left z] at goal
      rw [hr.1 r,goal,add_right_comm]
      exact add_le_add_left (start_l.1 z) _
    intro nz
    rw [ite_eq_right nz] at r
    rw [off _ hx.r r,add_zero,start_l.2 nz]
  · intro y _ hy i hi t ht ex ey
    have l := hy.l.use hl.2.2.2.2 i (hi.trans le_self_add)
    rcases weight_step hab n with flat | inc
    · obtain ⟨xl,sx⟩ := idle flat x hx (by rw [ex]; norm_num [lo,start,pair_inj])
      obtain ⟨yl,sy⟩ := idle flat y hy (by rw [ey]; norm_num [Reverse.hi,start,pair_inj])
      rw [sx,sy,l _ (ht.trans le_self_add) (xl.trans ex) (yl.trans ey)]
      unfold W
      rw [flat]
    obtain ⟨xl,xr⟩ := lab.lo_step hx.pos ex (hx.rise inc)
    obtain ⟨yl,yr⟩ := lab.hi_step hy.pos ey (hy.rise inc)
    rw [add,ct.add _ hy.pos (hy.eq.trans_lt lt),add_add_add_comm,
      l _ (add_le_add_left ht _) xl yl,W_step inc (weight_mono hab (succ_le.mpr lt))]
    by_cases yes : seen P i t
    · rw [off _ hx.r (by simpa [yes] using xr),
        (hy.r.use (ih lt)).1 (by simpa [yes] using yr),zero_add,add_right_comm]
    rw [off _ hy.r (by simpa [yes] using yr),hr.1 (by simpa [yes] using xr),add_zero,
      add_right_comm]

end Positive_Trees.RCA.Reverse
