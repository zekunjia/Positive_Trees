module

public import Positive_Trees.FairMeasure
public import Positive_Trees.Forcing

/-! Conditions fix finitely many paths. Later paths come from a compact set of positive
measure, subject to a condition on finite lists preserved by almost every next choice. -/

@[expose] public section
namespace Positive_Trees

open MeasureTheory Fair

def Fits (u : List RealCode) (B : Set RealCode) (G : RealCode) : Prop :=
  (∀ i (hi : i < u.length), row G i = u[i]) ∧ ∀ i ≥ u.length, row G i ∈ B

structure Stem where
  stem : List RealCode
  pool : Set RealCode
  compact : IsCompact pool
  positive : 0 < μ.real pool
  side : List RealCode → Prop
  start : side []
  next : ∀ w, side w → ∀ᵐ x ∂μ, x ∈ pool → side (w ++ [x])

namespace Stem

def Refines (q p : Stem) : Prop :=
  q.pool ⊆ p.pool ∧ ∃ w, q.stem = p.stem ++ w ∧ (∀ x ∈ w, x ∈ p.pool) ∧
    ∀ v, q.side v → p.side (w ++ v)

instance : Preorder Stem where
  le := Refines
  le_refl p := ⟨Set.Subset.rfl,[],by simp,by simp,by simp⟩
  le_trans r q p := by
    rintro ⟨h₁,w,hw,wm,sw⟩ ⟨h₂,v,hv,vm,sv⟩
    refine ⟨h₁.trans h₂,v ++ w,by rw [hw,hv,List.append_assoc],?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (vm x) (fun hy => h₂ (wm x hy))
    · intro u hu
      rw [List.append_assoc]
      exact sv _ (sw _ hu)

variable {p q : Stem}

theorem pool_mono (h : q ≤ p) : q.pool ⊆ p.pool := h.1

theorem length_mono (h : q ≤ p) : p.stem.length ≤ q.stem.length := by
  obtain ⟨_,w,hw,_⟩ := h
  simp [hw]

theorem fits_append {u w : List RealCode} {B C : Set RealCode} {G : RealCode}
    (h : Fits (u ++ w) C G) (hw : ∀ x ∈ w, x ∈ B) (hs : C ⊆ B) :
    Fits u B G := by
  constructor
  · intro i hi
    rw [h.1 i (by simp; omega), List.getElem_append_left hi]
  · intro i hi
    by_cases hl : i < (u ++ w).length
    · rw [h.1 i hl, List.getElem_append_right hi]
      exact hw _ (List.getElem_mem _)
    exact hs (h.2 _ (le_of_not_gt hl))

def restrict (p : Stem) (B : Set RealCode) (hs : B ⊆ p.pool) (hc : IsCompact B)
    (hm : 0 < μ.real B) : Stem where
  stem := p.stem
  pool := B
  compact := hc
  positive := hm
  side := p.side
  start := p.start
  next := fun w hw => (p.next w hw).mono fun _ h hx => h (hs hx)

theorem restrict_le (p : Stem) (B : Set RealCode) (hs : B ⊆ p.pool)
    (hc : IsCompact B) (hm : 0 < μ.real B) : p.restrict B hs hc hm ≤ p :=
  ⟨hs,[],by simp [restrict],by simp,by simp [restrict]⟩

theorem choose_ae {B : Set RealCode} (hm : 0 < μ.real B) {P : RealCode → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∃ x ∈ B, P x := by
  by_contra! hn
  have hz : μ B = 0 := measure_mono_null (t := {x | ¬P x}) (fun x hx => hn x hx)
    (ae_iff.mp h)
  exact (measureReal_ne_zero_iff (measure_ne_top μ B)).mp hm.ne' hz

theorem extend (p : Stem) (w : List RealCode)
    (hw : ∀ x ∈ w, x ∈ p.pool) (hv : p.side w) :
    ∃ q ≤ p, q.stem = p.stem ++ w := by
  let q : Stem := {
    stem := p.stem ++ w
    pool := p.pool
    compact := p.compact
    positive := p.positive
    side := fun v => p.side (w ++ v)
    start := by simpa
    next := fun v h => by simpa only [List.append_assoc] using p.next (w ++ v) h }
  exact ⟨q,⟨Set.Subset.rfl,w,rfl,hw,fun _ h => h⟩,rfl⟩

theorem longer (p : Stem) (n : ℕ) : ∃ q ≤ p, n ≤ q.stem.length := by
  induction n with
  | zero => exact ⟨p,le_rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨q,hq,hn⟩ := ih
    obtain ⟨x,hx,h⟩ := choose_ae q.positive (q.next [] q.start)
    obtain ⟨r,hr,he⟩ := q.extend [x] (by simpa) (h hx)
    exact ⟨r,hr.trans hq,by simp [he,hn]⟩

def complete (p : Stem) := Fits p.stem p.pool

theorem complete_nested (h : q ≤ p) {G : RealCode} (hc : q.complete G) : p.complete G := by
  obtain ⟨hs,w,hw,hm,_⟩ := h
  unfold complete at hc
  rw [hw] at hc
  exact fits_append hc hm hs

theorem complete_nonempty (p : Stem) : ∃ G, p.complete G := by
  obtain ⟨x,hx⟩ := nonempty_of_measureReal_ne_zero p.positive.ne'
  let g := fun n : ℕ => (p.stem.getD n.unpair.1 x) n.unpair.2
  have h (i : ℕ) : row g i = p.stem.getD i x := by funext k; simp [row,g]
  refine ⟨g,fun i hi => ?_,fun i hi => ?_⟩
  · rw [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  · rwa [h,List.getD_eq_getElem?_getD,List.getElem?_eq_none hi,Option.getD_none]

theorem complete_closed (p : Stem) (x : RealCode)
    (h : ∀ n, ∃ y, p.complete y ∧ seg y n = seg x n) : p.complete x := by
  choose y hy he using h
  have hl (i : ℕ) : Filter.Tendsto (fun n => row (y n) i) Filter.atTop
      (nhds (row x i)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (Nat.pair i j)] with n hn
    exact (seg_eq_iff.mp (he n) _ hn).symm
  constructor
  · intro i hi
    funext j
    let n := Nat.pair i j + 1
    exact (seg_eq_iff.mp (he n) _ (Nat.lt_succ_self _)).symm.trans
      (congrFun ((hy n).1 i hi) j)
  · exact fun i hi => p.compact.isClosed.mem_of_tendsto (hl i)
      (Filter.Eventually.of_forall fun n => (hy n).2 i hi)

def frame : Forcing.Frame Stem where
  complete := complete
  nonempty := complete_nonempty
  nested := complete_nested
  closed := complete_closed
  fixes p n := by
    obtain ⟨q,hq,hn⟩ := p.longer n
    refine ⟨q,hq,fun x y hx hy => seg_eq_iff.mpr fun i hi => ?_⟩
    have hl := lt_of_le_of_lt (Nat.unpair_left_le i) (hi.trans_le hn)
    have eq := congrFun ((hx.1 _ hl).trans (hy.1 _ hl).symm) i.unpair.2
    simpa [row] using eq

end Stem
end Positive_Trees
