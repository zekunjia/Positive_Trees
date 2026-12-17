module

public import Positive_Trees.ScheduleMass
public import Positive_Trees.ScheduleRule

@[expose] public section

open Set Filter MeasureTheory Topology

namespace Positive_Trees.Schedule

open Fair Comb Packet.Program

variable {b i j : ℕ} {x y z : RealCode}

theorem shorter (h : seg x j = seg y j) (hij : i ≤ j) : seg x i = seg y i :=
  seg_eq_iff.mpr fun r hr => seg_eq_iff.mp h r (hr.trans_le hij)

theorem swap (h : departs b i x y)
    (e : seg y (schedule b (i+1)) = seg z (schedule b (i+1))) :
    departs b i x z :=
  ⟨h.1.trans (shorter e ((incr b) (Nat.lt_succ_self _)).le),
   fun he => h.2 (he.trans e.symm)⟩

structure Plan (b : ℕ) where
  base : Stem
  hb : 1 ≤ b
  loc : ∀ x ∈ base.pool, ∀ y ∈ base.pool,
    seg x (schedule b base.stem.length) = seg y (schedule b base.stem.length)
  thick : rate base.stem.length * vol b base.stem.length < μ.real base.pool
  turn : ∀ x ∈ base.pool, ∀ i (hi : i < base.stem.length), departs b i base.stem[i] x

instance : Preorder (Plan b) := Preorder.lift Plan.base

variable (p : Plan b)

theorem at_root {y : RealCode} (hy : y ∈ p.base.pool) :
    p.base.pool ⊆ cell b p.base.stem.length y :=
  fun x hx => mem_seg.mpr (p.loc x hx y hy)

theorem stays {x : RealCode} (hi : p.base.stem.length < i)
    (hx : x ∈ cell b p.base.stem.length y) :
    cell b i x ⊆ cell b p.base.stem.length y :=
  fun _ hz => mem_seg.mpr ((shorter (mem_seg.mp hz) ((incr b) hi).le).trans (mem_seg.mp hx))

theorem reduced {q : Stem} (hq : q ≤ p.base) (he : q.stem = p.base.stem)
    (hm : rate p.base.stem.length * vol b p.base.stem.length < μ.real q.pool) :
    ∃ r : Plan b, r ≤ p ∧ r.base = q := by
  have sub := Stem.pool_mono hq
  let r : Plan b := {
    base := q
    hb := p.hb
    loc := by rw [he]; exact fun x hx y hy => p.loc x (sub hx) y (sub hy)
    thick := by rwa [he]
    turn := by rw [he]; exact fun x hx => p.turn x (sub hx) }
  exact ⟨r,hq,rfl⟩

def Strong (p : Plan b) :=
  vol b p.base.stem.length * (31/32) < μ.real p.base.pool

private theorem rate_lt (h : ℕ) : rate h < 31/32 :=
  (rate_anti (Nat.zero_le h)).trans_lt (by norm_num [rate])

theorem append_rows (k : ℕ) (R : ℕ → RealCode → Prop)
    (big : ∀ i < k, 0 < μ.real (p.base.pool ∩ {x | R i x})) :
    ∃ q ≤ p.base, q.pool = p.base.pool ∧
      q.stem.length = p.base.stem.length + k ∧
      ∀ i (_hi : i < k), ∀ l, l = p.base.stem.length + i → ∀ hl : l < q.stem.length,
        R i q.stem[l] := by
  induction k with
  | zero => exact ⟨_,le_rfl,rfl,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨q,hq,he,hl,hr⟩ := ih (fun i h => big i (by omega))
    have pos := big k (by omega)
    rw [← he] at pos
    obtain ⟨x,⟨hx,hx'⟩,hs⟩ := Stem.choose_ae pos (q.next [] q.start)
    let r : Stem := {
      stem := q.stem ++ [x]
      pool := q.pool
      compact := q.compact
      positive := q.positive
      side := fun v => q.side ([x] ++ v)
      start := hs hx
      next := fun v h => by simpa only [List.append_assoc] using q.next ([x] ++ v) h }
    have le : r ≤ q := ⟨Subset.rfl,[x],rfl,by simpa,fun _ h => h⟩
    refine ⟨r,le.trans hq,he, by simp [r,hl,Nat.add_assoc],?_⟩
    intro i hi l eq hlt
    dsimp only [r]
    by_cases il : i < k
    · rw [List.getElem_append_left (by omega : l < q.stem.length)]
      exact hr i il _ eq _
    have : i = k := by omega
    subst i
    rw [List.getElem_append_right (by omega : q.stem.length ≤ l)]
    simpa [show l - q.stem.length = 0 by omega] using hx'

theorem extend {q : Stem} (hq : q ≤ p.base) (eq : q.pool = p.base.pool)
    (ht : ∀ j (hj : j < q.stem.length), p.base.stem.length ≤ j → departs b j q.stem[j] y)
    (hm : rate q.stem.length * vol b q.stem.length <
      μ.real (q.pool ∩ cell b q.stem.length y)) :
    ∃ r : Plan b, r ≤ p ∧ r.base.stem = q.stem ∧
      r.base.pool = q.pool ∩ cell b q.stem.length y := by
  let D := q.pool ∩ cell b q.stem.length y
  have hc : IsCompact D := q.compact.inter_right (cylinder_clopen _).isClosed
  have hp := (mul_pos (rate_pos _) (vol_pos _ _)).trans hm
  let r := q.restrict D inter_subset_left hc hp
  have hd (x) (hx : x ∈ D) := mem_seg.mp hx.2
  refine ⟨⟨r,p.hb,fun x hx z hz => (hd x hx).trans (hd z hz).symm,hm,?_⟩,
    (q.restrict_le D inter_subset_left hc hp).trans hq,rfl,rfl⟩
  change ∀ x ∈ D, ∀ i (hi : i < q.stem.length), departs b i q.stem[i] x
  intro x hx i hi
  by_cases h : i < p.base.stem.length
  · obtain ⟨_,w,he,_⟩ := hq
    simp only [he, List.getElem_append_left h]
    exact p.turn x (eq ▸ hx.1) i h
  exact swap (ht i hi (le_of_not_gt h)) (shorter (hd x hx).symm ((incr b).monotone hi))

theorem longer (n : ℕ) : ∃ r ≤ p, n ≤ r.base.stem.length ∧ Strong r := by
  let h := p.base.stem.length
  obtain ⟨x,hx⟩ := nonempty_of_measureReal_ne_zero p.base.positive.ne'
  obtain ⟨D,sub,hc,hh,good⟩ := thin p.base.compact (at_root p hx)
    (fun _ hi _ hu => stays p hi hu)
  rw [cell_mass] at hh
  obtain ⟨m,hm,y,hy,dense⟩ := dense_at hc ((sub_pos.mpr p.thick).trans_le hh) b (max h n)
  have pos (i : ℕ) (hi : h ≤ i) : y ∈ clean p.base.pool b i := by
    rcases hi.eq_or_lt with rfl|lt
    · exact p.thick.trans_le (measureReal_mono (subset_inter Subset.rfl (at_root p (sub hy))))
    · exact good i lt hy
  have big (i : ℕ) (_hi : i < m-h) :
      0 < μ.real (p.base.pool ∩ {z | departs b (h+i) z y}) := by
    let j := h+i
    have large : rate j * vol b j < μ.real (p.base.pool ∩ cell b j y) :=
      pos j (Nat.le_add_right _ _)
    rw [show p.base.pool ∩ {z | departs b j z y} =
        (p.base.pool ∩ cell b j y) \ cell b (j+1) y by
      ext z; simp [departs,cell, and_assoc]]
    have he := measureReal_sdiff_add_inter (μ := μ) (s := p.base.pool ∩ cell b j y)
      (show MeasurableSet (cell b (j+1) y) from (cylinder_clopen _).isClosed.measurableSet)
    have le : μ.real (p.base.pool ∩ cell b j y ∩ cell b (j+1) y) ≤
        μ.real (cell b (j+1) y) := measureReal_mono inter_subset_right
    rw [cell_mass] at le
    linarith only [he,le,large,mass_gap p.hb j]
  obtain ⟨q,hq,eq,len,turn⟩ := append_rows p (m-h) _ big
  have lm : q.stem.length = m := len.trans (Nat.add_sub_of_le ((le_max_left _ _).trans hm))
  have bump : vol b q.stem.length * (31/32) < μ.real (q.pool ∩ cell b q.stem.length y) := by
    rw [lm,eq]
    exact dense.trans_le (measureReal_mono (inter_subset_inter_left _ sub) (measure_ne_top μ _))
  obtain ⟨r,hr,e₁,e₂⟩ := extend p hq eq (y := y) (by
    intro j hj lo
    change h ≤ j at lo
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact turn i (by omega) _ rfl hj)
    (lt_trans (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (rate_lt _) (vol_pos _ _)) bump)
  exact ⟨r,hr,by rw [e₁,lm]; omega,by unfold Strong; rwa [e₁,e₂]⟩

def Linked (b : ℕ) (G : RealCode) := ∀ i j : ℕ, i < j → departs b i (row G i) (row G j)

def frame (b : ℕ) : Forcing.Frame (Plan b) where
  complete p := p.base.complete
  nonempty p := p.base.complete_nonempty
  nested h := Stem.complete_nested h
  closed p := p.base.complete_closed
  fixes p n := by
    obtain ⟨q,hq,hn,_⟩ := longer p n
    refine ⟨q,hq,fun x y hx hy => seg_eq_iff.mpr fun i hi => ?_⟩
    have hl := lt_of_le_of_lt (Nat.unpair_left_le i) (hi.trans_le hn)
    have eq := congrFun ((hx.1 _ hl).trans (hy.1 _ hl).symm) i.unpair.2
    simpa [row] using eq



end Positive_Trees.Schedule
