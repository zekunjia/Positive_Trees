module

public import Positive_Trees.StemProgram
public import Positive_Trees.Translations

@[expose] public section

namespace Positive_Trees.Sharp

open Encodable Translations Packet.Program

theorem prepend_path {T : Tree} (hT : Closed T) {w : Word} {x : RealCode}
    (hx : Path (shift T w) x) : Path T (prepend w x) := by
  intro n
  apply hT (seg_mono _ (Nat.le_add_left n w.length))
  rw [seg_prepend]
  exact hx n

/-- Uniformly recode each tree above its specified prefix. -/
theorem shift_codes {c : ℕ → RealCode} (hc : Computable₂ c) {u : ℕ → Word} (hu : Primrec u) :
    ∃ b : ℕ → RealCode, Computable₂ b ∧ ∀ j, unpack (b j) = shift (unpack (c j)) (u j) := by
  refine ⟨fun j n => c j (encode (u j ++ Search.word n)), ?_, ?_⟩
  · exact hc.comp .fst (Primrec.encode.comp
      (Primrec.list_append.comp (hu.comp .fst) (Search.pr_word.comp .snd))).to_comp
  · intro j
    funext w
    simp [unpack, shift]

def insertRows (u : ℕ → Word) (y : RealCode) : RealCode := fun z =>
  prepend (u z.unpair.1) (row y z.unpair.1) z.unpair.2

@[simp] theorem row_insertRows (u : ℕ → Word) (y : RealCode) (i : ℕ) :
    row (insertRows u y) i = prepend (u i) (row y i) := by
  funext j
  simp only [row, insertRows, Nat.unpair_pair]

/-- Compile a program on the prefixed table into one on the original table,
uniformly in the fresh oracle. -/
theorem pullback {u : ℕ → Word} (hu : Primrec u) (p : Packet.Program ∅) :
    ∃ q : Packet.Program ∅, ∀ y, run y q = run (insertRows u y) p := by
  let addr (z : ℕ) := Nat.pair z.unpair.1 (z.unpair.2 - (u z.unpair.1).length)
  let pick (n : ℕ) :=
    let z := n.unpair.1
    if z.unpair.2 < (u z.unpair.1).length then ((u z.unpair.1).getD z.unpair.2 false).toNat
    else n.unpair.2
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have w := hu.comp l
  have len := Primrec.list_length.comp w
  have ha : Primrec addr := Primrec₂.natPair.comp l (Primrec.nat_sub.comp r len)
  have hs : Primrec pick := Primrec.ite ((Primrec.nat_lt.comp r len).comp l)
    (((Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp w r)).comp l) r
  obtain ⟨a, ha⟩ := compile_old (Total.prim (O := ∅) ha)
  obtain ⟨s, hs⟩ := compile_old (Total.prim (O := ∅) hs)
  refine p.substitute (Set.Subset.refl _) (.comp s (.pair (.pair .left .right) (.comp .fresh a)))
    (insertRows u) ?_
  intro y
  funext z
  simp only [run, hs, ha, tape, ← Part.pure_eq_some, pure_bind, map_pure, pure_seq, Nat.pair_unpair]
  by_cases h : z.unpair.2 < (u z.unpair.1).length <;>
    simp [pick, addr, insertRows, prepend, row, h, List.getD_eq_getElem?_getD]

end Positive_Trees.Sharp
