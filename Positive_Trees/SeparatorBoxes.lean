module

public import Positive_Trees.SharpSearch

@[expose] public section

namespace Positive_Trees.Separator

open Sharp Packet.Program Nat.Partrec Nat.Partrec.Code Encodable

def flagged (a : Code) (j t : ℕ) (w : Word) : Prop :=
  ∃ k ∈ List.range t,
    evaln t a (Nat.pair j (encode (w ++ Search.word k))) = some (encode false)

def eligible (a : Code) (d n j t : ℕ) (A : List Word) : Prop :=
  large d n A ∨
    (d - 1) * 2^n = d * width (fun w => w ∈ A) n ∧
    (∃ w ∈ Density.words n, flagged a j t w) ∧
    ∀ w ∈ Density.words n, flagged a j t w → w ∉ A

def candidates (n : ℕ) := vectors (masks (Density.words n)) n

def permitted (a : Code) (d n t : ℕ) (B : Box) : Prop :=
  ∀ j < n, eligible a d n j t (B.getD j [])

def hits (a : Code) (ps : Programs) (d e n t i : ℕ) : Prop :=
  ∀ B ∈ candidates n, permitted a d n t B →
    ∃ v ∈ cells n, inside B v ∧ mark a ps i e v

private theorem common {a : Code} {d n j t : ℕ} (hd : 2 ≤ d) (A : ℕ → List Word)
    (h : ∀ i < d, eligible a d n j t (A i)) :
    ∃ w : Word, w.length = n ∧ ∀ i < d, w ∈ A i := by
  classical
  let S := levelWords (fun _ => True) n
  let D (i : ℕ) := S \ levelWords (fun w => w ∈ A i) n
  have size : S.card = 2^n := by simp [S, card_levelWords, width]
  have count (i) : d * (D i).card = d * 2^n - d * width (fun w => w ∈ A i) n := by
    have sub : levelWords (fun w => w ∈ A i) n ⊆ S := by
      intro w hw
      exact mem_levelWords.mpr ⟨trivial, (mem_levelWords.mp hw).2⟩
    unfold D
    rw [Finset.card_sdiff_of_subset sub, size, card_levelWords, Nat.mul_sub]
  have weak (i) (hi : i ∈ Finset.range d) : d * (D i).card ≤ 2^n := by
    have ha := h i (Finset.mem_range.mp hi)
    rw [count]
    rcases ha with hl | ⟨he, _⟩
    · rw [large, Nat.sub_mul, Nat.one_mul] at hl
      omega
    · rw [Nat.sub_mul, Nat.one_mul] at he
      omega
  have lt : ((Finset.range d).biUnion D).card < S.card := by
    by_cases hx : ∃ i ∈ Finset.range d, d * (D i).card < 2^n
    · apply lt_of_le_of_lt Finset.card_biUnion_le
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [Finset.mul_sum, size]
      simpa using Finset.sum_lt_sum weak hx
    have eq (i) (hi : i < d) : ¬large d n (A i) := by
      intro hl
      apply hx
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [large, Nat.sub_mul, Nat.one_mul] at hl
      have : 0 < 2^n := Nat.pow_pos (by decide)
      rw [count]
      omega
    have h0 : 0 < d := by omega
    obtain ⟨w, hw, hf⟩ := ((h 0 h0).resolve_left (eq 0 h0)).2.1
    have mem (i) (hi : i < d) : w ∈ D i := by
      refine Finset.mem_sdiff.mpr ⟨mem_levelWords.mpr ⟨trivial, (Density.mem_words _ _).mp hw⟩, ?_⟩
      intro hmem
      exact ((h i hi).resolve_left (eq i hi)).2.2 w hw hf (mem_levelWords.mp hmem).1
    let D' i := if i = 0 then (D i).erase w else D i
    have sub : (Finset.range d).biUnion D ⊆ (Finset.range d).biUnion D' := by
      intro v hv
      obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
      apply Finset.mem_biUnion.mpr
      by_cases he : v = w
      · subst v
        exact ⟨1, Finset.mem_range.mpr hd, by simpa [D'] using mem 1 hd⟩
      · exact ⟨i, hi, by unfold D'; split <;> simp [he, hv]⟩
    apply lt_of_le_of_lt ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Finset.mul_sum, size]
    have hw' (i) (hi : i ∈ Finset.range d) : d * (D' i).card ≤ 2^n := by
      apply le_trans _ (weak i hi)
      apply Nat.mul_le_mul_left
      unfold D'
      split
      · exact Finset.card_le_card (Finset.erase_subset _ _)
      · exact le_rfl
    have hlt : d * (D' 0).card < 2^n := by
      apply lt_of_lt_of_le _ (weak 0 (Finset.mem_range.mpr h0))
      apply Nat.mul_lt_mul_of_pos_left _ h0
      simpa [D'] using Finset.card_erase_lt_of_mem (mem 0 h0)
    simpa using Finset.sum_lt_sum hw' ⟨0, Finset.mem_range.mpr h0, hlt⟩
  obtain ⟨w, hw, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨w, (mem_levelWords.mp hw).2, fun i hi => ?_⟩
  by_contra hx
  exact hne (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_sdiff.mpr ⟨hw, fun hh => hx (mem_levelWords.mp hh).1⟩⟩)

theorem hits_of_total {a : Code} {ps : Programs} {d n e : ℕ} (hd : 2 ≤ d)
    (hm : ∀ v ∈ cells n, ∃ i < d, mark a ps i e v) (t : ℕ) : ∃ i, hits a ps d e n t i := by
  by_contra! hn
  unfold hits at hn
  push Not at hn
  choose B _ hp hbad using hn
  have hs (j : ℕ) : ∃ w : Word, w.length = n ∧
      ∀ i < d, j < n → w ∈ (B i).getD j [] := by
    by_cases hj : j < n
    · obtain ⟨w, hw, ha⟩ := common hd (fun i => (B i).getD j [])
        (fun i _ => hp i j hj)
      exact ⟨w, hw, fun i hi _ => ha i hi⟩
    · exact ⟨List.replicate n false, by simp, fun _ _ hj' => (hj hj').elim⟩
  choose f hf ha using hs
  have hv : blockList f n ∈ cells n := by
    refine mem_cells.mpr ⟨by simp, fun j hj => ?_⟩
    rw [blockList_get f [] hj, hf]
  obtain ⟨i, hi, hm'⟩ := hm _ hv
  refine hbad i _ hv ?_ hm'
  intro j hj
  rw [blockList_length] at hj
  rw [blockList_get f [] hj]
  exact ha j i hi hj

end Positive_Trees.Separator
