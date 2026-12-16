module

public import Positive_Trees.SeparatorSearch
public import Positive_Trees.Saturation
public import Positive_Trees.ArrayRank

@[expose] public section

namespace Positive_Trees.Separator

open Sharp Fair Packet.Program Nat.Partrec Nat.Partrec.Code Encodable

private theorem seen_mono {a : Code} {n j s t : ℕ} (hst : s ≤ t) :
    seen a n j s → seen a n j t := by
  rintro ⟨w, hw, k, hk, h⟩
  exact ⟨w, hw, k, List.mem_range.mpr ((List.mem_range.mp hk).trans_le hst), evaln_mono hst h⟩

theorem nonfull_iff {a : Code} {c : ℕ → RealCode} (ha : presents a c)
    (ht : ∀ j, Closed (unpack (c j))) (j n : ℕ) :
    μ.real {x | Path (unpack (c j)) x} ≠ 1 ↔ ∃ t, seen a n j t := by
  rw [Ne, full_iff]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    let z := v ++ List.replicate n false
    have hz : ¬unpack (c j) z := fun h => hv (ht j (List.prefix_append _ _) h)
    have he : c j (encode z) = false := Bool.eq_false_iff.mpr hz
    have hh : encode false ∈ eval a (Nat.pair j (encode z)) := by
      rw [ha, he]
      exact Part.mem_some _
    obtain ⟨s, hs⟩ := evaln_complete.mp hh
    let k := encode (z.drop n)
    refine ⟨s+k+1, z.take n, (Density.mem_words _ _).mpr (by simp [z]), k,
      List.mem_range.mpr (by omega), ?_⟩
    rw [show Search.word k = z.drop n from Search.word_encode _, List.take_append_drop]
    exact evaln_mono (by omega : s ≤ s+k+1) hs
  · rintro ⟨t, w, _, k, _, he⟩ hall
    have hh := evaln_sound he
    rw [ha, Part.mem_some_iff] at hh
    exact Bool.false_ne_true ((encode_injective hh).trans (hall _))

private def readyAt (a : Code) (w : Word) (n t : ℕ) : Prop :=
  ∀ j < n, w.getD j false = true → seen a n j t

private theorem wait_prim (a : Code) :
    PrimrecPred (fun p : Word × ℕ × ℕ => readyAt a p.1 p.2.1 p.2.2) := by
  have step : PrimrecRel (fun j (p : Word × ℕ × ℕ) =>
      p.1.getD j false = true → seen a p.2.1 j p.2.2) := by
    have u : Primrec (fun q : ℕ × Word × ℕ × ℕ => q.2.2) := Primrec.snd.comp .snd
    exact prim_imp (Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.fst.comp .snd) .fst) (.const true))
      ((seen_prim a).comp ((Primrec.fst.comp u).pair (Primrec.fst.pair (Primrec.snd.comp u))))
  apply (step.forall_mem_list.comp (Primrec.list_range.comp (Primrec.fst.comp .snd)) .id).of_eq
  simp [readyAt]

private theorem read_bit (X : RealCode) {j n : ℕ} (hj : j < n) :
    (seg X n).getD j false = X j := by simp [seg, List.getD_eq_getElem?_getD, hj]

theorem wait_bound {a : Code} {c : ℕ → RealCode} {X : RealCode} {O : Tapes}
    (ha : presents a c) (ht : ∀ j, Closed (unpack (c j))) (ho : computes O X)
    (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) :
    ∃ b, Total O b ∧ ∀ n t, b n ≤ t → ∀ j < n, X j = true → seen a n j t := by
  classical
  let test (p : ℕ) := if readyAt a (Search.word p.unpair.1) p.unpair.2.unpair.1
    p.unpair.2.unpair.2 then 0 else 1
  have hp : Primrec test :=
    Primrec.ite ((wait_prim a).comp
      ((Search.pr_word.comp (Primrec.fst.comp Primrec.unpair)).pair
        (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))) (.const 0) (.const 1)
  let f (k : ℕ) := if readyAt a (seg X k.unpair.1) k.unpair.1 k.unpair.2 then 0 else 1
  have hf : Total O f := by
    have reads := (Packet.ArrayCheck.read_segment ho).comp Total.left
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (reads.pair (Total.prim Primrec.id)))
    intro k
    simp [f, test]
  have ex (n) : ∃ t, f (Nat.pair n t) = 0 := by
    have ok (j) : ∃ t, X j = true → seen a n j t := by
      by_cases h : X j = true
      · obtain ⟨t, h'⟩ := (nonfull_iff ha ht j n).mp (hx j h)
        exact ⟨t, fun _ => h'⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose s hs using ok
    refine ⟨(Finset.range n).sup s, ?_⟩
    simp only [f, Nat.unpair_pair, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    intro j hj
    rw [read_bit X hj]
    exact fun h => seen_mono (Finset.le_sup (f := s) (Finset.mem_range.mpr hj)) (hs j h)
  refine ⟨_, Total.least hf ex, fun n t h j hj hj' => ?_⟩
  have hh : readyAt a (seg X n) n (Nat.find (ex n)) := by
    simpa [f] using Nat.find_spec (ex n)
  exact seen_mono h (hh j hj ((read_bit X hj).trans hj'))

theorem allowed_product {d n t : ℕ} {a : Code} {c : ℕ → RealCode} (hd : 2 ≤ d)
    (ha : presents a c) (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (h : ∀ j < n, saturatedAt d (unpack (c j)) n → seen a n j t) :
    ∃ B ∈ candidates n, permitted a d n t B ∧ ∀ v ∈ cells n, inside B v →
      ∀ j < v.length, supported (unpack (c j)) (v.getD j []) := by
  classical
  let A (j : ℕ) := (Density.words n).filter (supported (unpack (c j)))
  refine ⟨blockList A n, (mem_vectors ([] : List Word)).mpr ⟨by simp, ?_⟩, ?_, ?_⟩
  · intro j hj
    rw [blockList_get A [] hj]
    exact filter_mem_masks _ _
  · intro j hj
    rw [blockList_get A [] hj]
    have he : levelWords (fun w => w ∈ A j) n = levelWords (supported (unpack (c j))) n := by
      ext w
      simp [mem_levelWords, A, Density.mem_words, and_comm]
    rcases (support_ge hd (hm j) n).eq_or_lt with eq | lt
    · have hs : saturatedAt d (unpack (c j)) n := eq.symm
      right
      refine ⟨by rw [← card_levelWords, he]; exact eq, h j hj hs, ?_⟩
      rintro w hw ⟨k, _, hk⟩ hw'
      have hall := full_of_saturated hd (hm j) hs ((Density.mem_words _ _).mp hw)
        (of_decide_eq_true (List.mem_filter.mp hw').2)
      have hh := evaln_sound hk
      rw [ha, Part.mem_some_iff] at hh
      exact Bool.false_ne_true ((encode_injective hh).trans (hall _ (List.prefix_append _ _)))
    · left
      rw [large, ← card_levelWords, he]
      exact lt
  · intro v hv hi j hj
    have hw := hi j hj
    rw [blockList_get A [] (hj.trans_le (mem_cells.mp hv).1.le)] at hw
    exact of_decide_eq_true (List.mem_filter.mp hw).2

end Positive_Trees.Separator
