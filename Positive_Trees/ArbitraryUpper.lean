module

public import Positive_Trees.BinaryChoice
public import Positive_Trees.SharpRestriction

public section

namespace Positive_Trees

namespace Sharp

open Packet.Program Translations Nat.Partrec Encodable

private theorem supported_table {d n : ℕ} {c : ℕ → RealCode} (hd : 2 ≤ d)
    (hm : ∀ j, admissible d (unpack (c j))) {v : Cell} (hv : v ∈ cells n)
    (hs : ∀ j < v.length, supported (unpack (c j)) (v.getD j [])) :
    ∃ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) ∧ seg y v.length = raw v := by
  have h (j : ℕ) : supported (unpack (c j)) (v.getD j []) := by
    by_cases hj : j < v.length
    · exact hs j hj
    have hpos := many_supported hd (unpack (c j)) (hm j) 0
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hpos))
    obtain ⟨hp, hl⟩ := mem_levelWords.mp hw
    rw [List.eq_nil_of_length_eq_zero hl] at hp
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)] using hp
  have ex (j : ℕ) : ∃ x, Path (unpack (c j)) x ∧ x ∈ cylinder (v.getD j []) :=
    MeasureTheory.nonempty_of_measureReal_ne_zero (h j).ne'
  choose f hf he using ex
  let y : RealCode := fun t => f t.unpair.1 t.unpair.2
  refine ⟨y, fun j => ?_, ?_⟩
  · rw [show row y j = f j by funext k; simp [row, y]]
    exact hf j
  obtain ⟨hl, hw⟩ := mem_cells.mp hv
  apply List.ext_getElem (by rw [seg_length, raw_length])
  intro t ht hr
  rw [seg_length] at ht
  have hj := (Nat.unpair_left_le t).trans_lt (ht.trans_le hl.le)
  have hk := (Nat.unpair_right_le t).trans_lt (ht.trans_le hl.le)
  have heq : seg (f t.unpair.1) (v.getD t.unpair.1 []).length = v.getD t.unpair.1 [] := he _
  rw [hw _ hj] at heq
  have hh : (raw v).getD t false = (v.getD t.unpair.1 []).getD t.unpair.2 false :=
    blockList_get _ _ ht
  rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] at hh
  simpa [List.getD_eq_getElem?_getD, hk, seg, y] using hh.symm

/-- Compactness is needed only on the product of the path sets. -/
private theorem supported_stage {d : ℕ} {c : ℕ → RealCode} {ps : Programs}
    (hd : 2 ≤ d) (hm : ∀ j, admissible (d+1) (unpack (c j)))
    (h : covers d c ps) (a : Code) (e : ℕ) :
    ∃ n, ∀ v ∈ cells n, (∀ j < v.length, supported (unpack (c j)) (v.getD j [])) →
      ∃ i < d, mark a ps i e v := by
  let K := {y : RealCode | ∀ j, Path (unpack (c j)) (row y j)}
  have hK : IsCompact K := by
    rw [show K = ⋂ j, {y : RealCode | Path (unpack (c j)) (row y j)} by ext; simp [K]]
    refine (isClosed_iInter fun j => ?_).isCompact
    have hr : Continuous (fun y => row y j) := continuous_pi fun k => continuous_apply (Nat.pair j k)
    exact (Fair.compact_paths (unpack (c j))).isClosed.preimage hr
  have local_hit (y : K) : ∃ r, ∀ v : Cell, r ≤ v.length → seg y.val r <+: raw v →
      ∃ i < d, mark a ps i e v := by
    obtain ⟨p, hp, f, hf, hr⟩ := h y y.property
    obtain ⟨r, hs⟩ := (run_prefix_iff Packet.RealTapes.empty p y e _).mp (hr e)
    exact ⟨r, fun v hv hprefix => ⟨f e, hf.1 e, Or.inr ⟨p, hp,
      evalPrefix_mono Packet.RealTapes.empty hv hprefix hs⟩⟩⟩
  choose r hr using local_hit
  let U (y : K) := cylinder (seg y.val (r y))
  have hc : K ⊆ ⋃ y, U y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_seg.mpr rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => (Fair.cylinder_clopen _).isOpen) hc
  refine ⟨s.sup r, fun v hv hsupp => ?_⟩
  obtain ⟨y, hy, he⟩ := supported_table (by omega) hm hv hsupp
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hs (show y ∈ K from hy))
  have hle : r x ≤ v.length := (Finset.le_sup hx).trans (mem_cells.mp hv).1.ge
  apply hr x v hle
  rw [← he, ← mem_seg.mp hxy]
  exact seg_mono y hle

/-- The support product is the extra box, in addition to one obstruction per color. -/
private theorem arbitrary_robust {d : ℕ} {c : ℕ → RealCode} {ps : Programs}
    (hd : 2 ≤ d) (hm : ∀ j, admissible (d+1) (unpack (c j)))
    (h : covers d c ps) (a : Code) (e : ℕ) :
    ∃ n, ∃ i < d+1, robust a ps (d+1) e n i := by
  obtain ⟨n, hn⟩ := supported_stage hd hm h a e
  have hd' : 2 ≤ d+1 := by omega
  obtain ⟨S, hS, hs⟩ := support_box hd' hm n
  refine ⟨n, ?_⟩
  by_contra! hbad
  have miss (i : ℕ) : ∃ B ∈ boxes (d+1) n, (i = d → B = S) ∧
      (i < d → ∀ v ∈ cells n, inside B v → ¬mark a ps i e v) := by
    by_cases hi : i < d
    · have hf := hbad i (by omega)
      unfold robust at hf
      push Not at hf
      obtain ⟨B, hB, hb⟩ := hf
      exact ⟨B, hB, fun he => (hi.ne he).elim, fun _ => hb⟩
    · exact ⟨S, hS, fun _ => rfl, fun hi' => (hi hi').elim⟩
  choose B hB hlast hmiss using miss
  obtain ⟨v, hv, hin⟩ := common_cell hd' B (fun i _ => hB i)
  have hinS := hin d (by omega)
  rw [hlast d rfl] at hinS
  obtain ⟨i, hi, hmark⟩ := hn v hv (hs v hv hinS)
  exact hmiss i hi v hv (hin i (by omega)) hmark

private theorem arbitrary_not_cover {d : ℕ} {c : ℕ → RealCode} (hd : 2 ≤ d)
    (ht : ∀ j, Closed (unpack (c j))) (hm : ∀ j, admissible (d+1) (unpack (c j)))
    (ps : Programs) : ¬ covers d c ps := by
  classical
  intro h
  -- A presentation of the full tree never produces an outside mark.
  obtain ⟨a, ha⟩ := presentation (c := fun _ _ => true) (Computable.const true).to₂
  obtain ⟨e, i, n, hi, hr⟩ := diagonal_of_robust (arbitrary_robust hd hm h a)
  have hd' : 2 ≤ d+1 := by omega
  obtain ⟨S, hS, hs⟩ := support_box hd' hm n
  obtain ⟨v, hv, hin, hmark⟩ := hr S hS
  have good : ¬ outside a v := valid_not_outside ha (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨p, hp, wrong⟩ := mark_sound hmark good
  obtain ⟨u, hu, hpref, hmass⟩ := restrict_rows hd' ht hm hv (hs v hv hin)
  let b (j k : ℕ) := c j (encode (u j ++ Search.word k))
  have hb (j) : unpack (b j) = shift (unpack (c j)) (u j) := by
    funext w
    simp [b, unpack, shift]
  have ht' (j) : Closed (unpack (b j)) := by rw [hb]; exact shift_closed (ht j) _
  have hm' (j) : admissible (d+1) (unpack (b j)) := by rw [hb]; exact hmass j
  have bad : ∀ y, seg y v.length = raw v → ¬ComputesDNC d y p := by
    rintro y hy ⟨f, hf, hrun⟩
    exact hf.2 e (Part.mem_unique (wrong _ hy) (hrun e) ▸ hi)
  obtain ⟨qs, hl, hq⟩ := remove_program ht h hv hu hpref hb hp bad
  exact arbitrary_not_cover hd ht' hm' qs hq
termination_by ps.length

end Sharp

/-- For arbitrary trees the threshold uses one more label than the output range.
No presentation of the family is supplied to the programs. -/
theorem no_finite_dnc_arbitrary {d : ℕ} (hd : 2 ≤ d) {T : ℕ → Tree}
    (ht : ∀ j, Closed (T j))
    (hm : ∀ j, 1 - 1 / ((d : ℝ) + 1) < Fair.μ.real {x | Path (T j) x} ∨
      (1 - 1 / ((d : ℝ) + 1) ≤ Fair.μ.real {x | Path (T j) x} ∧ ¬ ∃ r : ℕ, d+1 = 2^r))
    (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ j, Path (T j) (row y j)) ∧ ∀ p ∈ ps, ¬ComputesDNC d y p := by
  classical
  let c (j k : ℕ) := decide (T j (Search.word k))
  have he (j) : unpack (c j) = T j := by funext w; simp [unpack, c]
  have h := Sharp.arbitrary_not_cover (c := c) hd (fun j => by rw [he]; exact ht j)
    (fun j => by simpa only [Sharp.admissible, he, Nat.cast_add, Nat.cast_one] using hm j) ps
  simp only [Sharp.covers, he] at h
  push Not at h
  exact h

/-- For binary output, the endpoint two thirds already rules out finite lists. -/
theorem no_finite_binary_dnc_arbitrary {T : ℕ → Tree} (ht : ∀ j, Closed (T j))
    (hm : ∀ j, (2 : ℝ) / 3 ≤ Fair.μ.real {x | Path (T j) x})
    (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ j, Path (T j) (row y j)) ∧ ∀ p ∈ ps, ¬ComputesBinaryDNC y p := by
  apply no_finite_dnc_arbitrary (d := 2) le_rfl ht _ ps
  intro j
  refine Or.inr ⟨?_, ?_⟩
  · norm_num
    linarith [hm j]
  rintro ⟨r, hr⟩
  by_cases h : 2 ≤ r
  · have : 2^2 ≤ (2 : ℕ)^r := Nat.pow_le_pow_right (by decide) h
    omega
  rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;> norm_num at hr

end Positive_Trees
