module

public import Positive_Trees.Transfer

@[expose] public section

namespace Positive_Trees.Packet.Program

open List Small

variable {O : Tapes}

theorem masks_prim : Primrec masks := by
  let step (_ : List Word) (p : Word × List (List Word)) :=
    p.2 ++ p.2.map (p.1 :: ·)
  have hs : Primrec₂ step :=
    (Primrec.list_append.comp (Primrec.snd.comp .snd)
      (Primrec.list_map (Primrec.snd.comp .snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd).to₂)).to₂
  apply (Primrec.list_foldr .id (.const [[]]) hs).of_eq
  intro L
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [step, id] at ih ⊢
    rw [List.foldr_cons, ih, masks]

theorem initialWords_prim : Primrec initialWords :=
  Primrec.list_flatMap (Primrec.list_range.comp .succ) (words_prim.comp .snd).to₂

theorem shadow_prim : PrimrecRel (fun v A => shadow A v) := by
  have one : PrimrecRel (fun w v : Word => v <+: w) := by
    refine (Primrec.eq.comp .snd
      (Primrec.list_take.comp (Primrec.list_length.comp .snd) .fst)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  exact (one.exists_mem_list.comp .snd .fst).primrecRel

theorem goodMask_prim : PrimrecRel goodMask := by
  classical
  have one : PrimrecRel (fun m A => 3 * 2^m ≤ 4 * width (shadow A) m) := by
    refine (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (.const 3) (Primrec.list_length.comp (words_prim.comp .fst)))
      (Primrec.nat_mul.comp (.const 4) (Primrec.list_length.comp
        (shadow_prim.listFilter.comp (words_prim.comp .fst) .snd)))).primrecRel.of_eq ?_
    intro m A
    rw [words_length, width_filter]
  exact (one.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp .snd))
    .fst).primrecRel

theorem fits_prim (σ : Word) : PrimrecRel (fits σ) := by
  have digit : PrimrecRel (fun i : ℕ => fun p : Word × ℕ × Word =>
      Nat.pair p.2.1 i < p.2.2.length →
        p.2.2.getD (Nat.pair p.2.1 i) false = (σ ++ p.1).getD i false) := by
    have z : Primrec (fun p : ℕ × Word × ℕ × Word => p.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp .snd)
    have k : Primrec (fun p : ℕ × Word × ℕ × Word => Nat.pair p.2.2.1 p.1) :=
      Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst
    exact impl_prim (Primrec.nat_lt.comp k (Primrec.list_length.comp z))
      (Primrec.eq.comp ((Primrec.list_getD false).comp z k)
        ((Primrec.list_getD false).comp
          (Primrec.list_append.comp (.const σ) (Primrec.fst.comp .snd)) .fst))
  have cand : PrimrecRel (fun u : Word => fun p : ℕ × Word =>
      ∀ i ∈ List.range p.2.length, Nat.pair p.1 i < p.2.length →
        p.2.getD (Nat.pair p.1 i) false = (σ ++ u).getD i false) :=
    (digit.forall_mem_list.comp (Primrec.list_range.comp
      (Primrec.list_length.comp (Primrec.snd.comp .snd))) .id).primrecRel
  have one : PrimrecRel (fun j : ℕ => fun p : Word × List Word =>
      ∃ u ∈ p.2, ∀ i ∈ List.range p.1.length, Nat.pair j i < p.1.length →
        p.1.getD (Nat.pair j i) false = (σ ++ u).getD i false) :=
    (cand.exists_mem_list.comp (Primrec.snd.comp .snd)
      (Primrec.pair .fst (Primrec.fst.comp .snd))).primrecRel
  exact (one.forall_mem_list.comp (Primrec.list_range.comp
    (Primrec.list_length.comp .fst)) .id).primrecRel

private def test (e : Program O) (σ : Word) (b : Trace) (n r o : ℕ) : Prop :=
  ∀ A ∈ masks (Density.words n), goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ e.printsPrefix o z r b

private theorem test_prim (e : Program O) (σ : Word)
    {α : Type} [Primcodable α] {a : α → Trace} {n r o : α → ℕ}
    (ha : Primrec a) (hn : Primrec n) (hr : Primrec r) (ho : Primrec o) :
    PrimrecPred (fun x => test e σ (a x) (n x) (r x) (o x)) := by
  have cand : PrimrecRel (fun z : Word => fun p : List Word × α =>
      fits σ z p.1 ∧ e.printsPrefix (o p.2) z (r p.2) (a p.2)) :=
    ((fits_prim σ).comp .fst (Primrec.fst.comp .snd)).and
      (e.printsPrefix_prim (ho.comp (Primrec.snd.comp .snd)) .fst
        (hr.comp (Primrec.snd.comp .snd)) (ha.comp (Primrec.snd.comp .snd)))
  have one : PrimrecRel (fun A : List Word => fun x : α =>
      goodMask A (n x) → ∃ z ∈ initialWords (n x),
        fits σ z A ∧ e.printsPrefix (o x) z (r x) (a x)) :=
    impl_prim (goodMask_prim.comp .fst (hn.comp .snd))
      (cand.exists_mem_list.comp (initialWords_prim.comp (hn.comp .snd)) .id)
  exact one.forall_mem_list.comp (masks_prim.comp (words_prim.comp hn)) .id

private theorem test_iff (hr : RealTapes O) (e : Program O) (σ : Word) (b : Trace) (n : ℕ) :
    e.covered σ (region b) n ↔ ∃ r, test e σ b n r (e.snapshot r) := by
  let P (A : List Word) (r : ℕ) := goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ e.printsPrefix (e.snapshot r) z r b
  have mono : ∀ A i j, i ≤ j → P A i → P A j := by
    intro A i j le h ha
    obtain ⟨z, hz, hf, hp⟩ := h ha
    exact ⟨z, hz, hf, printsPrefix_mono hr le (prefix_refl _) hp⟩
  constructor
  · intro h
    apply uniform_stage (masks (Density.words n)) P mono
    intro A ha
    by_cases hg : goodMask A n
    · obtain ⟨z, hz, hf, hb⟩ := h A ha hg
      obtain ⟨r, hp⟩ := (box_iff hr _ _ _).mp hb
      exact ⟨r, fun _ => ⟨z, hz, hf, hp⟩⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  · rintro ⟨r, h⟩ A ha hg
    obtain ⟨z, hz, hf, hp⟩ := h A ha hg
    exact ⟨z, hz, hf, (box_iff hr _ _ _).mpr ⟨r, hp⟩⟩

theorem transfer_enumerable (hr : RealTapes O) (e : Program O) (σ : Word) :
    enumerable O (e.transfer σ) :=
  enumerable_of_check hr e _ (test e σ) (test_prim e σ)
    (fun b _ => (transfer_iff_covered hr e σ _).trans (exists_congr (test_iff hr e σ b)))

end Positive_Trees.Packet.Program
