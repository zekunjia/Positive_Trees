module

public import Positive_Trees.SharpCover
public import Positive_Trees.SharpMass
public import Positive_Trees.SharpShift

@[expose] public section

namespace Positive_Trees.Sharp

open Fair Packet.Program Translations

def admissible (d : ℕ) (T : Tree) : Prop :=
  1 - 1 / (d : ℝ) < μ.real {x | Path T x} ∨
    (1 - 1 / (d : ℝ) ≤ μ.real {x | Path T x} ∧ ¬ ∃ r : ℕ, d = 2^r)

private theorem support_box {d : ℕ} {c : ℕ → RealCode} (hd : 2 ≤ d)
    (hm : ∀ j, admissible d (unpack (c j))) (n : ℕ) :
    ∃ B ∈ boxes d n, ∀ v ∈ cells n, inside B v →
      ∀ j < v.length, supported (unpack (c j)) (v.getD j []) := by
  classical
  let A (j : ℕ) := (Density.words n).filter (supported (unpack (c j)))
  refine ⟨blockList A n, mem_boxes.mpr ⟨by simp, ?_⟩, ?_⟩
  · intro j hj
    rw [blockList_get A [] hj]
    refine ⟨filter_mem_masks _ _, ?_⟩
    have he : levelWords (fun w => w ∈ A j) n = levelWords (supported (unpack (c j))) n := by
      ext w
      simp [mem_levelWords, A, Density.mem_words, and_comm]
    rw [large, ← card_levelWords, he]
    exact many_supported hd (unpack (c j)) (hm j) n
  · intro v hv hin j hj
    have h := hin j hj
    rw [blockList_get A [] (hj.trans_le (mem_cells.mp hv).1.le)] at h
    exact of_decide_eq_true (List.mem_filter.mp h).2

private theorem raw_insert {v : Cell} {n : ℕ} (hv : v ∈ cells n) {u : ℕ → Word}
    (hu : ∀ j < n, v.getD j [] <+: u j) (y : RealCode) :
    seg (insertRows u y) v.length = raw v := by
  obtain ⟨hl, hw⟩ := mem_cells.mp hv
  apply List.ext_getElem (by rw [seg_length, raw_length])
  intro t ht hr
  rw [seg_length] at ht
  have hj := (Nat.unpair_left_le t).trans_lt (ht.trans_le hl.le)
  have hk : t.unpair.2 < (v.getD t.unpair.1 []).length :=
    (Nat.unpair_right_le t).trans_lt ((ht.trans_le hl.le).trans_le (hw _ hj).ge)
  have hh : (raw v).getD t false = ((v.getD t.unpair.1 []).getD t.unpair.2 false) :=
    blockList_get _ _ ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hh
  rw [hh]
  obtain ⟨z, hz⟩ := hu _ hj
  simp only [seg, List.getElem_ofFn, insertRows, prepend, ← hz, List.length_append,
    Nat.lt_add_right z.length hk, ↓reduceDIte, List.getElem_append_left hk]

private theorem restrict_rows {d n : ℕ} {c : ℕ → RealCode} (hd : 2 ≤ d)
    (ht : ∀ j, Closed (unpack (c j))) (hm : ∀ j, admissible d (unpack (c j)))
    {v : Cell} (hv : v ∈ cells n)
    (hs : ∀ j < v.length, supported (unpack (c j)) (v.getD j [])) :
    ∃ u : ℕ → Word, Primrec u ∧ (∀ j < n, v.getD j [] <+: u j) ∧
      ∀ j, admissible d (shift (unpack (c j)) (u j)) := by
  have ha (j : ℕ) : ∃ w : Word, j < n → v.getD j [] <+: w ∧
      1 - 1 / (d : ℝ) < μ.real {x | Path (shift (unpack (c j)) w) x} := by
    by_cases hj : j < n
    · have hd' : 0 < d := by omega
      have hq : 1 - 1 / (d : ℝ) < 1 := sub_lt_self _ (by positivity)
      obtain ⟨w, hw⟩ := restore (ht j) (hs j (hj.trans_le (mem_cells.mp hv).1.ge)) hq
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => (hj h).elim⟩
  choose f hf using ha
  refine ⟨fun j => (blockList f n).getD j [], (Primrec.list_getD []).comp (.const _) .id,
    fun j hj => ?_, fun j => ?_⟩
  · simp only [blockList_get f [] hj]
    exact (hf j hj).1
  · by_cases hj : j < n
    · simp only [blockList_get f [] hj]
      exact Or.inl (hf j hj).2
    · have hs : shift (unpack (c j)) [] = unpack (c j) := by funext w; simp [shift]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simpa using Nat.le_of_not_lt hj : (blockList f n).length ≤ j), hs] using hm j

private theorem eliminate {d : ℕ} {c : ℕ → RealCode} {ps : Programs} (hd : 2 ≤ d)
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, admissible d (unpack (c j))) (h : covers d c ps) :
    ∃ b : ℕ → RealCode, Computable₂ b ∧ (∀ j, Closed (unpack (b j))) ∧
      (∀ j, admissible d (unpack (b j))) ∧ ∃ qs, qs.length < ps.length ∧ covers d b qs := by
  classical
  obtain ⟨a, ha⟩ := presentation hc
  obtain ⟨e, i, n, hi, hr⟩ := diagonal hd (cover_stage hd ha h)
  obtain ⟨B, hB, hs⟩ := support_box hd hm n
  obtain ⟨v, hv, hin, hv'⟩ := hr B hB
  have supp := hs v hv hin
  have good := valid_not_outside ha ht (v := v)
    (fun j hj => mem_of_supported (supp j hj))
  obtain ⟨p, hp, wrong⟩ := mark_sound hv' good
  obtain ⟨u, hu, hu', hd'⟩ := restrict_rows hd ht hm hv supp
  obtain ⟨b, hb, hb'⟩ := shift_codes hc hu
  choose F hF using pullback hu
  refine ⟨b, hb, fun j => ?_, fun j => ?_, (ps.erase p).map F, ?_, ?_⟩
  · rw [hb']
    exact shift_closed (ht j) _
  · rw [hb']
    exact hd' j
  · have : 0 < ps.length := List.length_pos_of_mem hp
    rw [List.length_map, List.length_erase_of_mem hp]
    omega
  · intro y hy
    have hy' : ∀ j, Path (unpack (c j)) (row (insertRows u y) j) := by
      intro j
      rw [row_insertRows]
      apply prepend_path (ht j)
      rw [← hb']
      exact hy j
    obtain ⟨q, hq, f, hf, hrun⟩ := h _ hy'
    have hne : q ≠ p := by
      rintro rfl
      have he := wrong _ (raw_insert hv hu' y)
      exact hf.2 e (Part.mem_unique he (hrun e) ▸ hi)
    refine ⟨F q, List.mem_map.mpr ⟨q, (List.mem_erase_of_ne hne).mpr hq, rfl⟩, f, hf, ?_⟩
    intro j
    rw [hF]
    exact hrun j

theorem not_cover {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j))) (hm : ∀ j, admissible d (unpack (c j))) (ps : Programs) :
    ¬ covers d c ps := by
  intro h
  obtain ⟨b, hb, ht', hm', qs, hl, hq⟩ := eliminate hd hc ht hm h
  exact not_cover hd hb ht' hm' qs hq
termination_by ps.length

end Positive_Trees.Sharp
