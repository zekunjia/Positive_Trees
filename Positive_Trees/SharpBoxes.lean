module

public import Positive_Trees.EffectiveTransfer
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Positive_Trees.Sharp

open Packet.Program

def vectors {α : Type} (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => A.flatMap fun a => (vectors A n).map (a :: ·)

private theorem vectors_prim {α : Type} [Primcodable α] :
    Primrec₂ (vectors (α := α)) := by
  let step (A : List α) (p : ℕ × List (List α)) := A.flatMap fun a => p.2.map (a :: ·)
  have hs : Primrec₂ step :=
    Primrec.list_flatMap .fst
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst))
        (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂
  apply (Primrec.nat_rec (.const [[]]) hs).of_eq
  intro A n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun L => step A (n, L)) ih

private theorem mem_vectors {α : Type} (z : α) {v A : List α} {n : ℕ} :
    v ∈ vectors A n ↔ v.length = n ∧ ∀ j < n, v.getD j z ∈ A := by
  induction n generalizing v with
  | zero => simp [vectors]
  | succ n ih =>
    cases v with
    | nil => simp [vectors]
    | cons a v =>
      simp [vectors, ih, Nat.forall_lt_succ_left, and_assoc, and_left_comm, and_comm]

abbrev Cell := List Word
abbrev Box := List (List Word)

def cells (n : ℕ) : List Cell := vectors (Density.words n) n

theorem cells_prim : Primrec cells := vectors_prim.comp words_prim .id

theorem mem_cells {v : Cell} {n : ℕ} :
    v ∈ cells n ↔ v.length = n ∧ ∀ j < n, (v.getD j []).length = n := by
  simp only [cells, mem_vectors ([] : Word), Density.mem_words]

def large (d n : ℕ) (A : List Word) : Prop :=
  (d - 1) * 2^n < d * width (fun w => w ∈ A) n

open scoped Classical in
noncomputable def boxes (d n : ℕ) : List Box :=
  vectors ((masks (Density.words n)).filter (large d n)) n

theorem mem_boxes {d n : ℕ} {B : Box} : B ∈ boxes d n ↔ B.length = n ∧
    ∀ j < n, B.getD j [] ∈ masks (Density.words n) ∧ large d n (B.getD j []) := by
  classical
  simp only [boxes, mem_vectors ([] : List Word), List.mem_filter, decide_eq_true_eq]

def inside (B : Box) (v : Cell) : Prop :=
  ∀ j < v.length, v.getD j [] ∈ B.getD j []

private theorem large_prim (d : ℕ) : PrimrecRel (fun A n => large d n A) := by
  classical
  refine (Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (.const (d-1)) (Primrec.list_length.comp (words_prim.comp .snd)))
    (Primrec.nat_mul.comp (.const d) (Primrec.list_length.comp
      (word_mem_prim.swap.listFilter.comp (words_prim.comp .snd) .fst)))).primrecRel.of_eq ?_
  intro A n
  rw [large, words_length, width_filter]

theorem boxes_prim (d : ℕ) : Primrec (boxes d) := by
  classical
  exact vectors_prim.comp ((large_prim d).listFilter.comp
    (masks_prim.comp words_prim) .id) .id

theorem inside_prim : PrimrecRel inside := by
  have step : PrimrecRel (fun j (p : Box × Cell) => p.2.getD j [] ∈ p.1.getD j []) :=
    word_mem_prim.comp ((Primrec.list_getD []).comp (Primrec.fst.comp .snd) .fst)
      ((Primrec.list_getD []).comp (Primrec.snd.comp .snd) .fst)
  apply (step.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).primrecRel.of_eq
  simp [inside]

def blockList {α : Type} (g : ℕ → α) (n : ℕ) : List α := (List.range n).map g

@[simp] theorem blockList_length {α : Type} (g : ℕ → α) (n : ℕ) :
    (blockList g n).length = n := by simp [blockList]

theorem blockList_get {α : Type} (g : ℕ → α) (z : α) {j n : ℕ} (hj : j < n) :
    (blockList g n).getD j z = g j := by simp [blockList, List.getD_eq_getElem?_getD, hj]

private theorem common_word {d n : ℕ} (hd : 2 ≤ d) (A : ℕ → List Word)
    (h : ∀ i < d, large d n (A i)) : ∃ w : Word, w.length = n ∧ ∀ i < d, w ∈ A i := by
  classical
  let S := levelWords (fun _ => True) n
  let D (i : ℕ) := S \ levelWords (fun w => w ∈ A i) n
  have size : S.card = 2^n := by simp [S, card_levelWords, width]
  have small (i) (hi : i ∈ Finset.range d) : d * (D i).card < 2^n := by
    have sub : levelWords (fun w => w ∈ A i) n ⊆ S := by
      intro w hw
      exact mem_levelWords.mpr ⟨trivial, (mem_levelWords.mp hw).2⟩
    have ha := h i (Finset.mem_range.mp hi)
    rw [large, Nat.sub_mul, Nat.one_mul] at ha
    have : 0 < 2^n := Nat.pow_pos (by decide)
    unfold D
    rw [Finset.card_sdiff_of_subset sub, size, card_levelWords, Nat.mul_sub]
    omega
  have lt : ((Finset.range d).biUnion D).card < S.card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Finset.mul_sum, size]
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : d ≠ 0))
      small
    simpa using hs
  obtain ⟨w, hw, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have hl := (mem_levelWords.mp hw).2
  refine ⟨w, hl, fun i hi => ?_⟩
  by_contra hx
  exact hne (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_sdiff.mpr ⟨hw, fun hh => hx (mem_levelWords.mp hh).1⟩⟩)

/-- Any `d` products of row sets of relative size above `1 - 1/d`
have a common cell. -/
theorem common_cell {d n : ℕ} (hd : 2 ≤ d) (B : ℕ → Box)
    (h : ∀ i < d, B i ∈ boxes d n) :
    ∃ v ∈ cells n, ∀ i < d, inside (B i) v := by
  have hs (j : ℕ) : ∃ w : Word, w.length = n ∧
      ∀ i < d, j < n → w ∈ (B i).getD j [] := by
    by_cases hj : j < n
    · obtain ⟨w, hw, ha⟩ := common_word (n := n) hd (fun i => (B i).getD j [])
        (fun i hi => ((mem_boxes.mp (h i hi)).2 j hj).2)
      exact ⟨w, hw, fun i hi _ => ha i hi⟩
    · exact ⟨List.replicate n false, by simp, fun _ _ hj' => (hj hj').elim⟩
  choose f hf ha using hs
  refine ⟨blockList f n, mem_cells.mpr ⟨by simp, ?_⟩, ?_⟩
  · intro j hj
    rw [blockList_get f [] hj, hf]
  · intro i hi j hj
    rw [blockList_length] at hj
    rw [blockList_get f [] hj]
    exact ha j i hi hj

end Positive_Trees.Sharp
