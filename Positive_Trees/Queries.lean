module

public import Positive_Trees.Extraction
public import Positive_Trees.ArrayRank

@[expose] public section
namespace Positive_Trees

open Encodable Search

theorem compute_tree {O : Tapes} {x : RealCode} (hx : computes O x)
    {T : Tree} {u : Word → ℕ} (hu : Primrec u)
    {P : Word → Word → Prop} (hp : PrimrecRel P)
    (correct : ∀ s, P (seg x (u s)) s ↔ T s) :
    ∃ r, computes O r ∧ unpack r = T := by
  classical
  let answer (n : ℕ) := if P (word n.unpair.1) (word n.unpair.2) then 1 else 0
  have ha : Primrec answer :=
    Primrec.ite (hp.comp (pr_word.comp (Primrec.fst.comp Primrec.unpair))
      (pr_word.comp (Primrec.snd.comp Primrec.unpair))) (.const 1) (.const 0)
  have reads := (Packet.ArrayCheck.read_segment hx).comp (Total.prim (hu.comp pr_word))
  have prog := (Total.prim ha).comp (reads.pair (Total.prim Primrec.id))
  refine ⟨fun n => decide (T (word n)), ?_, ?_⟩
  · apply Nat.RecursiveIn.of_eq prog
    intro n
    simp only [answer, Nat.unpair_pair, word_encode, id, tape, correct]
    by_cases h : T (word n) <;> simp [h]
  · funext s
    simp [unpack]

theorem IsIdeal.of_test {J : Set RealCode} (hj : IsIdeal J)
    {x : RealCode} (hx : x ∈ J)
    {T : Tree} {u : Word → ℕ} (hu : Primrec u)
    {P : Word → Word → Prop} (hp : PrimrecRel P)
    (correct : ∀ s, P (seg x (u s)) s ↔ T s) :
    (Domain.fromCodes J).trees T := by
  obtain ⟨r,hr,hT⟩ := compute_tree (x := x) (O := {tape x})
    (.oracle _ (Set.mem_singleton _)) hu hp correct
  exact ⟨r, hj.reduction hx hr, hT⟩

theorem computable_failure : ¬ PMinus (cone ∅) ∧ ¬ PPlain (cone ∅) := by
  constructor
  · intro h
    obtain ⟨g,hg,hsol⟩ := h _ Small.code_computes Small.code_closed Small.code_positive
    exact Small.no_computable_path _ (row_computes hg 0) (hsol.1 0)
  · intro h
    obtain ⟨r,hr,hsol⟩ := h _ Small.code_computes Small.code_closed Small.code_positive
    exact Packet.excludes Packet.initial r hr hsol

end Positive_Trees
