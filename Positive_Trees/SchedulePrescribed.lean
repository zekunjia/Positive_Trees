module

public import Positive_Trees.ScheduleStart
public import Positive_Trees.SchedulePreservation

@[expose] public section

open MeasureTheory Set Filter

namespace Positive_Trees.Schedule

open Fair Comb Packet Packet.Program Translations

variable {b : ℕ} {Q : Tree} {τ : Word} {O : ℕ → Tapes}
  {S C : ℕ → Tree} {d : ℕ → ℕ}

private theorem pool_tree {D : Set RealCode} (hc : IsCompact D) {r : ℕ}
    (hm : 1 / (2:ℝ)^r ≤ μ.real D) :
    ∃ W, Closed W ∧ (∀ x, Path W x → x ∈ D) ∧ ∀ n, 2^n ≤ 2^r * width W n := by
  let W : Tree := fun w => ∃ x ∈ D, x ∈ cylinder w
  refine ⟨W, fun _ _ hp ⟨x, hx, hw⟩ => ⟨x, hx, cyl_anti hp hw⟩, ?_, ?_⟩
  · intro x hx
    choose y hy he using (show ∀ n, ∃ y ∈ D, y ∈ cylinder (seg x n) from hx)
    refine hc.isClosed.mem_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall hy)
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (seg_eq_iff.mp (mem_seg.mp (he n)) i hn).symm
  · intro n
    have sub : D ⊆ {x | W (seg x n)} := fun x hx => ⟨x, hx, mem_seg.mpr rfl⟩
    have h := hm.trans (measureReal_mono sub)
    rw [level_mass, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h
    exact_mod_cast h

/-- Retain a compact part of the current cell satisfying all tail requests.
The retained quarter-cell still exceeds the threshold for a plan. -/
theorem request_pool (p : Plan b) (hs : Strong p) (hl : 3 ≤ p.base.stem.length)
    (hc : ∀ k, Closed (C k)) (hp : ∀ k, Positive (C k)) :
    ∃ r ≤ p, ∃ v : ℕ → Word, ∀ x ∈ r.base.pool, ∀ k, Path (C k) (prepend (v k) x) := by
  let h := p.base.stem.length
  let r := schedule b h + 1
  have m : 1 / (2:ℝ)^r ≤ μ.real p.base.pool := by
    rw [show 1 / (2:ℝ)^r = vol b h * (1/2) by unfold r vol; rw [pow_succ, div_mul_div_comm, one_mul]]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ)/2 ≤ 31/32) (vol_pos b h).le).trans hs.le
  obtain ⟨W, hw, hsub, hwid⟩ := pool_tree p.base.compact m
  obtain ⟨v, hv⟩ := retain hwid hc hp
  let D := {x | Path (diagonal W C v) x}
  have hd : IsCompact D := compact_paths _
  have sub : D ⊆ p.base.pool := fun x hx => hsub x ((path_iff hc x).mp hx).1
  have mass : 1 / (2:ℝ)^(r+1) ≤ μ.real D := by
    apply measure_ge_of_levels (diagonal_closed hw hc)
    intro n
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hv n
  have big : rate h * vol b h < μ.real D := by
    rw [mul_comm]
    apply lt_of_lt_of_le _ mass
    rw [show 1 / (2:ℝ)^(r+1) = vol b h * (1/4) by
      unfold r vol; rw [pow_succ, pow_succ, mul_assoc, div_mul_div_comm, one_mul]; norm_num]
    exact mul_lt_mul_of_pos_left ((rate_anti hl).trans_lt (by norm_num [rate])) (vol_pos _ _)
  have pos := (mul_pos (rate_pos _) (vol_pos _ _)).trans big
  obtain ⟨q, hq, he⟩ := reduced p (p.base.restrict_le D sub hd pos) rfl big
  refine ⟨q, hq, v, fun x hx => ?_⟩
  rw [he] at hx
  exact ((path_iff (W := W) (v := v) hc x).mp hx).2

/-- Simultaneous requests with a prescribed schedule and a prescribed finite
prefix of the joined tape. The tail offset is common to all requests. -/
theorem prescribed (ho : ∀ i, (O i).Finite) (hr : ∀ i, RealTapes (O i))
    (hi : ∀ i, invariant (S i) (d i) (O i)) (hb : 1 ≤ b) (hc : Closed Q)
    (hp : ∀ x, Path Q x → ∀ n, 0 < μ.real ({z | Path Q z} ∩ cylinder (seg x n)))
    (split : ∀ x, Path Q x → ∀ i, ∃ y, Path Q y ∧ departs b i y x)
    (hw : ∃ g y, seg g τ.length = τ ∧ Scheduled Q g y (schedule b))
    (cc : ∀ k, Closed (C k)) (cp : ∀ k, Positive (C k)) :
    ∃ G Y h, seg G τ.length = τ ∧ Scheduled Q G Y (schedule b) ∧ Path Q Y ∧
      (∀ i, invariant (S i) (d i + 1) (insert (tape G) (O i))) ∧
      ∀ k, ∃ v, ∀ j, Path (C k) (prepend v (row G (h+j))) := by
  obtain ⟨g, y, pref, sched⟩ := hw
  obtain ⟨p, hs, hl, _, fits, inv⟩ := initial_many (τ := τ) ho hr hi hb
    (compact_paths Q) hp split ⟨g, pref, sched.paths, linked_of_scheduled sched⟩
  obtain ⟨q, hq, v, hv⟩ := request_pool p hs hl cc cp
  obtain ⟨G, hG, link, hI⟩ := preserve ho hr q (fun r h => inv r (h.trans hq))
  obtain ⟨he, rows⟩ := fits G (Stem.complete_nested hq hG)
  obtain ⟨Y, hY⟩ := scheduled link rows
  refine ⟨G, Y, q.base.stem.length, he, hY, ?_, hI, fun k => ⟨v k, fun j =>
    hv _ (hG.2 _ (Nat.le_add_right _ _)) k⟩⟩
  intro n
  apply hc (seg_mono Y ((incr b).id_le n))
  rw [← Comb.agrees hY (le_refl (schedule b n))]
  exact rows n _

end Positive_Trees.Schedule
