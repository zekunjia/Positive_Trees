module

public import Positive_Trees.SharpMass
public import Positive_Trees.SharpBoxes
import all Positive_Trees.SharpBoxes

@[expose] public section

namespace Positive_Trees.AdviceSearch

open Fair MeasureTheory Sharp Packet.Program

def Enough (d : ℕ) (K : Set RealCode) : Prop :=
  1 - 1 / (d : ℝ) < μ.real K ∨
    (1 - 1 / (d : ℝ) ≤ μ.real K ∧ ¬ ∃ r : ℕ, d = 2^r)

open scoped Classical in
noncomputable def candidates (d n : ℕ) : Box :=
  (masks (Density.words n)).filter (large d n)

theorem candidates_prim (d : ℕ) : Primrec (candidates d) := by
  classical
  exact (large_prim d).listFilter.comp (masks_prim.comp words_prim) .id

/-- One surviving candidate consists of words whose cylinders all meet the advice. -/
def Valid (K : Set RealCode) (d n : ℕ) (B : Box) : Prop :=
  (∀ A ∈ B, large d n A) ∧ ∃ A ∈ B, ∀ w ∈ A, ∃ x ∈ K, x ∈ cylinder w

variable {d n : ℕ} {B : Box} {K : Set RealCode}

theorem initial (hd : 1 ≤ d) (h : Enough d K) (n : ℕ) :
    Valid K d n (candidates d n) := by
  classical
  let T : Tree := fun w => ∃ x ∈ K, x ∈ cylinder w
  have hμ : μ.real K ≤ μ.real {x | Path T x} :=
    measureReal_mono (fun x hx m => ⟨x, hx, mem_seg.mpr rfl⟩)
  have many : (d-1)*2^n < d*(levelWords (supported T) n).card := by
    by_cases h₂ : 2 ≤ d
    · apply many_supported h₂
      exact h.imp (fun a => a.trans_le hμ) (fun a => ⟨a.1.trans hμ, a.2⟩)
    have := show d = 1 by omega
    subst d
    have pos : 0 < μ.real K := by
      have hp := h.resolve_right fun he => he.2 ⟨0, rfl⟩
      norm_num at hp
      exact hp
    have hp := (pos.trans_le hμ).trans_le (support_bound T n)
    have : 0 < ((levelWords (supported T) n).card : ℝ) :=
      (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2^n)).mp hp
    simp only [Nat.sub_self, zero_mul, one_mul]
    exact_mod_cast this
  let A := (Density.words n).filter (supported T)
  have hm : large d n A := by
    have he : levelWords (fun w => w ∈ A) n = levelWords (supported T) n := by
      ext w
      simp [mem_levelWords, A, Density.mem_words, and_comm]
    rw [large, ← card_levelWords, he]
    exact many
  unfold Valid candidates
  exact ⟨fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2,
    A, List.mem_filter.mpr ⟨filter_mem_masks _ _, decide_eq_true hm⟩,
    fun w hw => mem_of_supported (of_decide_eq_true (List.mem_filter.mp hw).2)⟩

private theorem exists_common (hd : 1 ≤ d) (h : Valid K d n B) (hs : B.length ≤ d) :
    ∃ w : Word, w.length = n ∧ ∀ A ∈ B, w ∈ A := by
  classical
  obtain ⟨A, ha, _⟩ := h.2
  by_cases h₂ : 2 ≤ d
  · have hl (i : ℕ) (_ : i < d) : large d n (B.getD i A) := by
      apply h.1
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : i < B.length
      · simp [hi]
      · simp [Nat.not_lt.mp hi, ha]
    obtain ⟨w, hw, hall⟩ := common_word h₂ _ hl
    refine ⟨w, hw, fun M hm => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    simpa [List.getD_eq_getElem?_getD, hj] using hall j (hj.trans_le hs)
  have hl := h.1 A ha
  have := show d = 1 by omega
  subst d
  rw [large, ← card_levelWords] at hl
  simp only [Nat.sub_self, zero_mul, one_mul] at hl
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hl
  obtain ⟨hw, hn⟩ := mem_levelWords.mp hw
  refine ⟨w, hn, ?_⟩
  intro A' ha'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha'
  have := show j = i by omega
  subst j
  exact hw

open scoped Classical in
noncomputable def pick (n : ℕ) (B : Box) : Word :=
  ((Density.words n).filter (fun w => ∀ A ∈ B, w ∈ A)).getD 0 []

theorem pick_prim : Primrec₂ pick := by
  classical
  exact ((Primrec.list_getD []).comp
    (word_mem_prim.forall_mem_list.swap.listFilter.comp (words_prim.comp .fst) .snd)
    (.const 0)).to₂

theorem pick_meets (hd : 1 ≤ d) (h : Valid K d n B) (hs : B.length ≤ d) :
    ∃ x ∈ K, pick n B = seg x n := by
  classical
  obtain ⟨w, hw, how⟩ := exists_common hd h hs
  have hm : w ∈ (Density.words n).filter (fun v => ∀ A ∈ B, v ∈ A) :=
    List.mem_filter.mpr ⟨by simpa only [Density.mem_words] using hw, decide_eq_true how⟩
  have hp : pick n B ∈ (Density.words n).filter (fun v => ∀ A ∈ B, v ∈ A) := by
    unfold pick
    generalize (Density.words n).filter (fun v => ∀ A ∈ B, v ∈ A) = L at *
    cases L <;> simp_all
  obtain ⟨hn, hh⟩ := List.mem_filter.mp hp
  obtain ⟨A, ha, he⟩ := h.2
  obtain ⟨x, hx, hc⟩ := he _ (of_decide_eq_true hh A ha)
  change seg x (pick n B).length = pick n B at hc
  simp only [Density.mem_words] at hn
  rw [hn] at hc
  exact ⟨x, hx, hc.symm⟩

private theorem mem_after {j i : ℕ} (hj : j < B.length) (hi : j ≠ i) :
    B[j] ∈ B.eraseIdx i := by
  rw [List.eraseIdx_eq_take_drop_succ]
  apply List.mem_append.mpr
  by_cases lt : j < i
  · exact Or.inl (List.mem_take_iff_getElem.mpr ⟨j, lt_min lt hj, rfl⟩)
  right
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨j-(i+1), by omega, ?_⟩
  congr 1
  omega

/-- Forbidding at most one deletion preserves a candidate compatible with the advice. -/
theorem discard {k : ℕ} (hk : 2 ≤ k) (h : Valid K d n B) :
    ∃ i : Fin k, ∀ j : Fin k, j ≠ i → Valid K d n (B.eraseIdx j.val) := by
  obtain ⟨A, ha, hgood⟩ := h.2
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
  have protect : ∃ i : Fin k, ∀ j : Fin k, j ≠ i → idx ≠ j.val := by
    by_cases lt : idx < k
    · exact ⟨⟨idx, lt⟩, fun _ h' he => h' (Fin.ext he.symm)⟩
    · exact ⟨⟨0, by omega⟩, fun j _ he => lt (he.symm ▸ j.isLt)⟩
  obtain ⟨i, hi⟩ := protect
  exact ⟨i, fun j hj => ⟨fun _ ha => h.1 _ (List.eraseIdx_subset ha),
    _, mem_after hidx (hi j hj), hgood⟩⟩

end Positive_Trees.AdviceSearch
