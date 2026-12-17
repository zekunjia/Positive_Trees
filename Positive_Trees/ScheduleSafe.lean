module

public import Positive_Trees.ScheduleFrame
public import Positive_Trees.ScheduleTransfer
public import Positive_Trees.StemTransfer

@[expose] public section

open MeasureTheory Set Topology

namespace Positive_Trees.Schedule

open Fair Comb Packet Packet.Program

variable {b d k : ℕ} {O : Tapes} {S : Tree} {p : Plan b} {g : RealCode} {σ : Word}
  {e : Program O} {f : Program (withStem O p.base.stem)} {D : Set RealCode}

private theorem tail_row (u : List RealCode) (g : RealCode) (i : ℕ) :
    row (attachRows u g) (u.length+i) = row g i := by
  rw [row_attachRows, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none, Nat.add_sub_cancel_left]

/-- A planned fragment is realizable to the precision read by its box.
We choose the first `k` new rows in neighbourhoods which preserve both
their planned turns and all tape bits used by the report. -/
private theorem realize_fragment
    (turn : ∀ i < k, departs b (p.base.stem.length+i) (row g i) (row g k))
    (pos : ∀ i < k, ∀ U ∈ 𝓝 (row g i), 0 < μ.real (p.base.pool ∩ U))
    (good : row g k ∈ clean p.base.pool b (p.base.stem.length+k)) :
    ∃ r ≤ p, ∀ g', r.base.complete (attachRows p.base.stem g') → seg g' k = seg g k := by
  let h := p.base.stem.length
  let n := max k (schedule b (h+k))
  let R (i : ℕ) := cylinder (seg (row g i) n)
  have big (i : ℕ) (hi : i < k) : 0 < μ.real (p.base.pool ∩ R i) :=
    pos i hi _ ((cylinder_clopen _).isOpen.mem_nhds (mem_seg.mpr rfl))
  obtain ⟨q, hq, hpool, len, hw⟩ := append_rows p k (fun i x => x ∈ R i) big
  have same (i : ℕ) (hi : i < k) (l : ℕ) (e : l = h+i) (hl : l < q.stem.length) :
      seg q.stem[l] n = seg (row g i) n := mem_seg.mp (hw i hi l e hl)
  have ht (j : ℕ) (hj : j < q.stem.length) (lo : h ≤ j) :
      departs b j q.stem[j] (row g k) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
    change q.stem.length = h+k at len
    have hi : i < k := by omega
    have he := same i hi _ rfl hj
    have le : schedule b (h+i+1) ≤ n :=
      ((incr b).monotone (by omega : h+i+1 ≤ h+k)).trans (le_max_right _ _)
    exact ⟨(shorter he (((incr b) (Nat.lt_succ_self _)).le.trans le)).trans (turn i hi).1,
      fun hne => (turn i hi).2 ((shorter he le).symm.trans hne)⟩
  obtain ⟨r, hr, hstem, _⟩ := Schedule.extend p hq hpool ht (by rw [len,hpool]; exact good)
  refine ⟨r, hr, fun g' hg => seg_ext fun m hm => ?_⟩
  have hi := (Nat.unpair_left_le m).trans_lt hm
  have hj := (Nat.unpair_right_le m).trans_lt (hm.trans_le (le_max_left _ (schedule b (h+k))))
  have hl : h + m.unpair.1 < q.stem.length := by rw [len]; exact Nat.add_lt_add_left hi _
  have hfit := hg.1
  rw [hstem] at hfit
  have eq : seg (row g' m.unpair.1) n = seg (row g m.unpair.1) n := by
    rw [← tail_row p.base.stem g', hfit _ hl]
    exact same _ hi _ rfl hl
  simpa only [row, Nat.pair_unpair] using seg_eq_iff.mp eq _ hj

private theorem planned_safe
    (ha : ∀ G V, f.canonical G V ↔ e.canonical (attachRows p.base.stem G) V)
    (hr : RealTapes (withStem O p.base.stem))
    (hf : (frame b).Ensures p (fun G => safe (e.canonical G) S))
    (hc : IsCompact D) (sub : D ⊆ p.base.pool) (hs : D ⊆ cylinder σ)
    (hm : μ.real (cylinder σ) * (7/8) < μ.real D)
    (cleanD : ∀ i ≥ p.base.stem.length, D ⊆ clean p.base.pool b i) :
    safe (f.planned σ b p.base.stem.length) S := by
  obtain ⟨T, ht, hsub, hpos⟩ := Fair.exists_large hc hs hm
  intro a hu h
  obtain ⟨g, hg, k, hk, hb⟩ := h T ht
  have pos (i : ℕ) (_hi : i < k) (U) (hU : U ∈ 𝓝 (row g i)) :
      0 < μ.real (p.base.pool ∩ U) :=
    (hpos _ (hg i) U hU).trans_le (measureReal_mono (inter_subset_inter_left U sub))
  obtain ⟨r, hrp, hs⟩ := realize_fragment (p := p) hk pos
    (cleanD _ (Nat.le_add_right _ _) (hsub (hg k)))
  obtain ⟨G, hG, safeG⟩ := (hf.mono hrp).realize
  have fit : p.base.complete G := Stem.complete_nested hrp hG
  obtain ⟨g', _, rfl⟩ := attachRows_iff.mp fit
  exact safeG a hu ((ha g' _).mp (box_sound hr (by rw [seg_length]; exact hs g' hG) hb))

private theorem restrict_of_failure
    (ha : ∀ G V, f.canonical G V ↔ e.canonical (attachRows p.base.stem G) V)
    (hr : RealTapes (withStem O p.base.stem))
    (hc : IsCompact D) (sub : D ⊆ p.base.pool) (hs : D ⊆ cylinder σ)
    (hm : μ.real (cylinder σ) * (7/8) < μ.real D)
    {V : Set RealCode} (hv : ¬ f.planned σ b p.base.stem.length V) :
    ∃ K ∈ p.base.Eligible (μ.real (cylinder σ) * (5/8)),
      ∀ G, Fits p.base.stem K G → Linked b G → ¬ e.canonical G V := by
  unfold planned at hv
  push Not at hv
  obtain ⟨T, ht, hT⟩ := hv
  have hl := lifted_compact σ T
  have hmass : μ.real (cylinder σ) * (5/8) ≤ μ.real (D ∩ lifted σ T) := by
    have hle : μ.real (D ∪ lifted σ T) ≤ μ.real (cylinder σ) :=
      measureReal_mono (union_subset hs (lifted_subset σ T))
    have he := measureReal_union_add_inter (μ := μ) (s := D) hl.isClosed.measurableSet
    linarith only [he, hm, hle, lifted_mass σ ht]
  refine ⟨D ∩ lifted σ T, ⟨inter_subset_left.trans sub, hc.inter_right hl.isClosed, hmass⟩, ?_⟩
  intro G hG link h
  obtain ⟨g, hg, rfl⟩ := attachRows_iff.mp hG
  obtain ⟨k, hk⟩ := (canonical_box_iff hr _ _ _).mp ((ha g _).mpr h)
  refine hT g (fun j => (hg j).2) k (fun i hi => ?_) hk
  simpa only [tail_row] using link _ _ (Nat.add_lt_add_left hi p.base.stem.length)

/-- Transfer a forced safety assertion to the old tapes and the fixed stem.
All omitted sets admit compact restrictions of more than half the current
cell's mass, on which linked completions cannot produce the report. -/
theorem transfer_step (e : Program O) (p : Plan b) (hs : Strong p) (hl : 3 ≤ p.base.stem.length)
    (hr : RealTapes (withStem O p.base.stem)) (hi : invariant S d (withStem O p.base.stem))
    (hf : (frame b).Ensures p (fun G => safe (e.canonical G) S)) :
    ∃ a : ℝ, vol b p.base.stem.length * (1/2) < a ∧ ∃ E : Family, ¬ passes E d ∧
      ∀ V, ¬ E V → ∃ K ∈ p.base.Eligible a,
        ∀ G, Fits p.base.stem K G → Linked b G → ¬ e.canonical G V := by
  obtain ⟨x, hx⟩ := nonempty_of_measureReal_ne_zero p.base.positive.ne'
  obtain ⟨D, sub, hc, hh, good⟩ := thin p.base.compact (at_root p hx)
    (fun _ hi _ hu => stays p hi hu)
  let σ := seg x (schedule b p.base.stem.length)
  have he : μ.real (cylinder σ) = vol b p.base.stem.length := cell_mass b _ x
  have hσ : D ⊆ cylinder σ := sub.trans (at_root p hx)
  have hm : μ.real (cylinder σ) * (7/8) < μ.real D := by
    rw [cell_mass] at hh
    rw [he]
    have bound : rate p.base.stem.length ≤ 1/32 :=
      (rate_anti hl).trans (by norm_num [rate])
    have hp := vol_pos b p.base.stem.length
    unfold Strong at hs
    linarith only [hh, hs, hp, mul_le_mul_of_nonneg_right bound hp.le]
  have cleanD (i : ℕ) (hi : p.base.stem.length ≤ i) : D ⊆ clean p.base.pool b i := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact fun _ hy => p.thick.trans_le
        (measureReal_mono (subset_inter Subset.rfl (at_root p (sub hy))))
    · exact good i hlt
  obtain ⟨f, ha⟩ := e.attach p.base.stem
  exact ⟨μ.real (cylinder σ) * (5/8), by
      rw [he]; exact mul_lt_mul_of_pos_left (by norm_num) (vol_pos _ _),
    f.planned σ b p.base.stem.length,
    hi _ (planned_upward _ _ _ _) (planned_enumerable hr _ _ _ _)
      (planned_safe ha hr hf hc sub hσ hm cleanD),
    fun _ hv => restrict_of_failure ha hr hc sub hσ hm hv⟩

end Positive_Trees.Schedule
