module

public import Positive_Trees.ScheduleFrame
public import Positive_Trees.StemStart

@[expose] public section

open MeasureTheory Set

namespace Positive_Trees.Schedule

open Fair Comb Packet Packet.Program

variable {b : ℕ} {Q : Set RealCode} {τ : Word} {O : ℕ → Tapes}
  {S : ℕ → Tree} {d : ℕ → ℕ}

/-- Pairwise departures follow from the common-spine formulation. -/
theorem linked_of_scheduled {T : Tree} {g y : RealCode}
    (hg : Scheduled T g y (schedule b)) : Linked b g := by
  intro i j hij
  refine ⟨(Comb.agrees hg (le_refl _)).trans (Comb.agrees hg ((incr b) hij).le).symm, ?_⟩
  obtain ⟨r, hr, ne⟩ := hg.leaves i
  exact fun he => ne ((seg_eq_iff.mp he _ hr).trans
    (hg.agrees j r (hr.trans_le ((incr b).monotone hij))))

private theorem choose_rows (side : List RealCode → Prop) (start : side [])
    (next : ∀ w, side w → ∀ᵐ x ∂μ, side (w ++ [x])) (R : ℕ → Set RealCode)
    (big : ∀ i, 0 < μ.real (R i)) (k : ℕ) :
    ∃ w : List RealCode, w.length = k ∧ side w ∧ ∀ i (hi : i < w.length), w[i] ∈ R i := by
  induction k with
  | zero => exact ⟨[], rfl, start, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hs, hmem⟩ := ih
    obtain ⟨x, hx, hs'⟩ := Stem.choose_ae (big k) (next w hs)
    refine ⟨w ++ [x], by simp [hw], hs', fun i hi => ?_⟩
    by_cases h : i < w.length
    · rw [List.getElem_append_left h]
      exact hmem i h
    rw [List.getElem_append_right (le_of_not_gt h)]
    have eq : i = k := by simp only [List.length_append, List.length_singleton] at hi; omega
    simpa [eq, hw] using hx

private def candidates (Q : Set RealCode) (b a : ℕ) (g y : RealCode) (i : ℕ) :=
  {x ∈ Q | departs b i x y ∧ (i < a → seg x a = seg (row g i) a)}

private theorem candidates_pos (hp : ∀ x ∈ Q, ∀ n, 0 < μ.real (Q ∩ cylinder (seg x n)))
    (split : ∀ x ∈ Q, ∀ i, ∃ y ∈ Q, departs b i y x)
    {g y : RealCode} (rows : ∀ i, row g i ∈ Q) (link : Linked b g)
    {a : ℕ} (hy : y ∈ Q ∩ cell b a (row g a)) (i : ℕ) :
    0 < μ.real (candidates Q b a g y i) := by
  obtain ⟨x, hx, turn, agree⟩ : (candidates Q b a g y i).Nonempty := by
    by_cases h : i < a
    · exact ⟨row g i, rows i, swap (link i a h)
        (shorter (mem_seg.mp hy.2).symm ((incr b).monotone h)), fun _ => rfl⟩
    · obtain ⟨x, hx, hd⟩ := split _ hy.1 i
      exact ⟨x, hx, hd, fun hi => (h hi).elim⟩
  let n := max a (schedule b (i+1))
  refine (hp x hx n).trans_le (measureReal_mono ?_)
  intro z hz
  have eq := mem_seg.mp hz.2
  have e := shorter eq (le_max_right _ _)
  exact ⟨hz.1, ⟨(shorter e ((incr b) (Nat.lt_succ_self _)).le).trans turn.1,
    fun he => turn.2 (e.symm.trans he)⟩, fun h => (shorter eq (le_max_left _ _)).trans (agree h)⟩

/-- Start in a compact set with full local support and splitting at every
scheduled interval. All completions retain the prescribed joined-tape prefix. -/
theorem initial_many (ho : ∀ i, (O i).Finite) (hr : ∀ i, RealTapes (O i))
    (hi : ∀ i, invariant (S i) (d i) (O i)) (hb : 1 ≤ b) (hc : IsCompact Q)
    (hp : ∀ x ∈ Q, ∀ n, 0 < μ.real (Q ∩ cylinder (seg x n)))
    (split : ∀ x ∈ Q, ∀ i, ∃ y ∈ Q, departs b i y x)
    (hw : ∃ g, seg g τ.length = τ ∧ (∀ i, row g i ∈ Q) ∧ Linked b g) :
    ∃ p : Plan b, Strong p ∧ 3 ≤ p.base.stem.length ∧ p.base.pool ⊆ Q ∧
      (∀ G, p.base.complete G → seg G τ.length = τ ∧ ∀ i, row G i ∈ Q) ∧
      ∀ q ≤ p.base, ∀ i, invariant (S i) (d i) (withStem (O i) q.stem) := by
  obtain ⟨g, pref, rows, link⟩ := hw
  let a := τ.length
  let D := Q ∩ cell b a (row g a)
  have hD : IsCompact D := hc.inter_right (cylinder_clopen _).isClosed
  obtain ⟨k, hk, y, hy, dense⟩ := dense_at hD (hp _ (rows a) _) b (max a 3)
  let side (w : List RealCode) := ∀ i, invariant (S i) (d i) (withStem (O i) w)
  have start : side [] := by simpa [side, withStem] using hi
  have next (w) (hw : side w) : ∀ᵐ x ∂μ, side (w ++ [x]) := by
    have step (i : ℕ) := RandomInvariant.step
      (withStem_finite (ho i) w) (withStem_real (hr i) w) (hw i)
    filter_upwards [ae_all_iff.mpr step] with x hx i
    rw [withStem_append_singleton]
    exact hx i
  obtain ⟨w, len, hs, mem⟩ := choose_rows side start next _
    (candidates_pos hp split rows link hy) k
  let B := D ∩ cell b k y
  have bpos : 0 < μ.real B := (mul_pos (vol_pos b k) (by norm_num : (0:ℝ) < 31/32)).trans dense
  let r : Stem := {
    stem := w
    pool := B
    compact := hD.inter_right (cylinder_clopen _).isClosed
    positive := bpos
    side := fun v => side (w ++ v)
    start := by simpa
    next := fun v hv => (next (w ++ v) hv).mono fun _ hx _ => by simpa [List.append_assoc] using hx }
  have low : rate k < 31/32 := (rate_anti (Nat.zero_le k)).trans_lt (by norm_num [rate])
  have eq (x) (hx : x ∈ B) : seg x (schedule b w.length) = seg y (schedule b w.length) := by
    rw [len]
    exact mem_seg.mp hx.2
  let p : Plan b := {
    base := r
    hb := hb
    loc := fun x hx z hz => (eq x hx).trans (eq z hz).symm
    thick := by
      change rate w.length * vol b w.length < μ.real B
      rw [len, mul_comm]
      exact (mul_lt_mul_of_pos_left low (vol_pos b k)).trans dense
    turn := fun x hx i h => swap (mem i h).2.1 (shorter (eq x hx).symm ((incr b).monotone h)) }
  have hl : max a 3 ≤ w.length := len.symm ▸ hk
  refine ⟨p, ?_, (le_max_right _ _).trans hl, fun _ hx => hx.1.1, ?_, ?_⟩
  · change vol b w.length * (31/32) < μ.real B
    rwa [len]
  · intro G hG
    change Fits w B G at hG
    refine ⟨Eq.trans (seg_ext ?_) pref, fun i => ?_⟩
    · intro m hm
      have hi : m.unpair.1 < a := (Nat.unpair_left_le m).trans_lt hm
      have hj := (Nat.unpair_right_le m).trans_lt hm
      have hi' := hi.trans_le ((le_max_left _ _).trans hl)
      have e := (mem _ hi').2.2 hi
      rw [← hG.1 _ hi'] at e
      simpa only [row, Nat.pair_unpair] using seg_eq_iff.mp e _ hj
    · by_cases h : i < w.length
      · rw [hG.1 i h]
        exact (mem i h).1
      exact (hG.2 i (le_of_not_gt h)).1.1
  · rintro q ⟨_, v, he, _, hside⟩
    have h : side (w ++ v) := by
      simpa only [List.append_nil] using (show side (w ++ (v ++ [])) from hside [] q.start)
    rw [he]
    exact h

end Positive_Trees.Schedule
