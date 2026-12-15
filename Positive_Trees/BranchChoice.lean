module

public import Positive_Trees.Paths
public import Positive_Trees.Relative

@[expose] public section
namespace Positive_Trees.ChoiceTree

open Encodable Search

/-- Reading the first bit of each row is a uniform operation on a path table. -/
theorem first_bits {O : Tapes} {g : RealCode} (hg : computes O g) :
    computes O (fun i => row g i 0) :=
  Total.comp (f := fun n => (g n).toNat) hg ((Total.prim Primrec.id).pair (Total.const 0))

/-- Iterating a choice of live child computes a path, with no oracle for the tree itself. -/
theorem path_of_choices {O : Tapes} {T : Tree} (ht : Closed T) (hi : InfiniteTree T)
    {f : RealCode} (hf : computes O f)
    (hc : ∀ w, Live T w → Live T (w ++ [f (encode w)])) :
    ∃ x, computes O x ∧ Path T x := by
  let step (i : ℕ) := encode (word i ++ [f i])
  have bits : Total O (fun i => (f i).toNat) := hf
  have hs : Total O step := by
    let add (p : ℕ) := encode (word p.unpair.1 ++ [decide (p.unpair.2 = 1)])
    have ha : Primrec add := Primrec.encode.comp (Primrec.list_concat.comp
      (pr_word.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 1)).decide)
    apply Nat.RecursiveIn.of_eq ((Total.prim ha).comp ((Total.prim Primrec.id).pair bits))
    intro i
    simp only [add, step, Nat.unpair_pair, id]
    cases f i <;> rfl
  let root := encode ([] : Word)
  let x : RealCode := fun n => f (step^[n] root)
  refine ⟨x, ?_, fun n => ?_⟩
  · have it := hs.iterate.comp ((Total.const root).pair (Total.prim Primrec.id))
    change Total O (fun n => (f (step^[n] root)).toNat)
    simpa only [Nat.unpair_pair, id] using bits.comp it
  · have inv : step^[n] root = encode (seg x n) ∧ Live T (seg x n) := by
      induction n with
      | zero =>
        simp only [Function.iterate_zero_apply, seg, List.ofFn_zero, root, true_and]
        intro m
        obtain ⟨t, h, e⟩ := hi m
        exact ⟨t, h, by simp, e.ge⟩
      | succ n ih =>
        have he : seg x (n+1) = seg x n ++ [x n] := by
          unfold seg
          rw [List.ofFn_succ', List.concat_eq_append]
          rfl
        rw [he, Function.iterate_succ_apply', ih.1, show x n = f (encode (seg x n)) from
          congrArg f ih.1]
        exact ⟨by simp [step], hc _ ih.2⟩
    obtain ⟨t, h, hp, _⟩ := inv.2 0
    exact ht hp h

end Positive_Trees.ChoiceTree
