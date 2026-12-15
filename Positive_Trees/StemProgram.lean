module

public import Positive_Trees.Stem
public import Positive_Trees.Canonical
public import Positive_Trees.Relative

@[expose] public section

namespace Positive_Trees

def withStem (O : Tapes) (u : List RealCode) : Tapes :=
  O ∪ tape '' {x | x ∈ u}

def attachRows : List RealCode → RealCode → RealCode
  | [], G => G
  | x :: u, G => fun k =>
    if k.unpair.1 = 0 then x k.unpair.2
    else attachRows u G (Nat.pair (k.unpair.1 - 1) k.unpair.2)

theorem row_attachRows (u : List RealCode) (G : RealCode) (i : ℕ) :
    row (attachRows u G) i = u.getD i (row G (i - u.length)) := by
  induction u generalizing i with
  | nil => simp [attachRows]
  | cons x u ih =>
    cases i with
    | zero => funext k; simp [row, attachRows, List.getD_eq_getElem?_getD]
    | succ i =>
      have hr : row (attachRows (x :: u) G) (i+1) = row (attachRows u G) i := by
        funext k
        simp [row, attachRows]
      rw [hr, ih]
      simp [List.getD_eq_getElem?_getD]

theorem attachRows_iff {B : Set RealCode} {u : List RealCode} {G : RealCode} :
    Fits u B G ↔ ∃ g, (∀ i, row g i ∈ B) ∧ attachRows u g = G := by
  constructor
  · intro h
    let g : RealCode := fun k => row G (k.unpair.1 + u.length) k.unpair.2
    have hg (i : ℕ) : row g i = row G (i + u.length) := by funext k; simp [row, g]
    have he (i : ℕ) : row (attachRows u g) i = row G i := by
      rw [row_attachRows, List.getD_eq_getElem?_getD]
      by_cases hi : i < u.length
      · rw [List.getElem?_eq_getElem hi, Option.getD_some, h.1 _ hi]
      · have le := le_of_not_gt hi
        rw [List.getElem?_eq_none le, Option.getD_none, hg, Nat.sub_add_cancel le]
    refine ⟨g, fun i => by rw [hg]; exact h.2 _ (Nat.le_add_left _ _), ?_⟩
    funext k
    simpa [row] using congrFun (he k.unpair.1) k.unpair.2
  · rintro ⟨g, hg, rfl⟩
    constructor
    · intro i hi
      rw [row_attachRows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
    · intro i hi
      rw [row_attachRows, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]
      exact hg _

namespace Packet.Program

variable {O U : Tapes}

/-- Compile a computation on old oracles only, for every possible fresh tape. -/
theorem compile_old {f : PF} (h : Nat.RecursiveIn O f) : ∃ e : Program O, ∀ G, run G e = f := by
  induction h with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ => exact ⟨.succ, fun _ => rfl⟩
  | left => exact ⟨.left, fun _ => rfl⟩
  | right => exact ⟨.right, fun _ => rfl⟩
  | oracle g hg => exact ⟨.old ⟨g, hg⟩, fun _ => rfl⟩
  | pair _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨d, hd⟩ := j
    exact ⟨.pair e d, fun G => by rw [run, he, hd]⟩
  | comp _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨d, hd⟩ := j
    exact ⟨.comp e d, fun G => by rw [run, he, hd]⟩
  | prec _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨d, hd⟩ := j
    exact ⟨.prec e d, fun G => by rw [run, he, hd]⟩
  | rfind _ i =>
    obtain ⟨e, he⟩ := i
    exact ⟨.rfind e, fun G => by rw [run, he]⟩

private def prev (n : ℕ) := Nat.pair (n.unpair.1 - 1) n.unpair.2

private def selectRow (n : ℕ) :=
  if n.unpair.1 = 0 then n.unpair.2.unpair.1 else n.unpair.2.unpair.2

private theorem prev_prim : Primrec prev :=
  Primrec₂.natPair.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (.const 1))
    (Primrec.snd.comp Primrec.unpair)

private theorem selectRow_prim : Primrec selectRow :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 0))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

theorem stem_tape (u : List RealCode) (h : ∀ x ∈ u, tape x ∈ O) :
    ∃ d : Program O, ∀ G, run G d = tape (attachRows u G) := by
  induction u with
  | nil => exact ⟨.fresh, fun _ => rfl⟩
  | cons x u ih =>
    obtain ⟨d, hd⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨p, hp⟩ := compile_old (Total.prim (O := O) prev_prim)
    obtain ⟨s, hs⟩ := compile_old (Total.prim (O := O) selectRow_prim)
    let t : Program O := .old ⟨tape x, h x List.mem_cons_self⟩
    have ht (G : RealCode) : run G t = tape x := rfl
    refine ⟨.comp s (.pair .left (.pair (.comp t .right) (.comp d p))), fun G => ?_⟩
    funext n
    have seq (a : ℕ → ℕ) (b : ℕ) : (Part.some a <*> Part.some b) = Part.some (a b) := by
      change (pure a <*> pure b : Part ℕ) = _
      rw [pure_seq]
      rfl
    simp [run, hs, ht, hd, hp, tape, seq, selectRow, attachRows, prev]
    split <;> rfl

/-- Substitute a uniform program for the fresh tape. -/
theorem substitute (e : Program O) (h : O ⊆ U) (d : Program U)
    (F : RealCode → RealCode) (hd : ∀ G, run G d = tape (F G)) :
    ∃ f : Program U, ∀ G, run G f = run (F G) e := by
  induction e with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ => exact ⟨.succ, fun _ => rfl⟩
  | left => exact ⟨.left, fun _ => rfl⟩
  | right => exact ⟨.right, fun _ => rfl⟩
  | old x => exact ⟨.old ⟨x.val, h x.property⟩, fun _ => rfl⟩
  | fresh => exact ⟨d, hd⟩
  | pair _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨t, ht⟩ := j
    exact ⟨.pair e t, fun G => by rw [run, he, ht, run]⟩
  | comp _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨t, ht⟩ := j
    exact ⟨.comp e t, fun G => by rw [run, he, ht, run]⟩
  | prec _ _ i j =>
    obtain ⟨e, he⟩ := i
    obtain ⟨t, ht⟩ := j
    exact ⟨.prec e t, fun G => by rw [run, he, ht, run]⟩
  | rfind _ i =>
    obtain ⟨e, he⟩ := i
    exact ⟨.rfind e, fun G => by rw [run, he, run]⟩

theorem attach_run (e : Program O) (u : List RealCode) :
    ∃ f : Program (withStem O u), ∀ G, run G f = run (attachRows u G) e := by
  obtain ⟨d, hd⟩ := stem_tape (O := withStem O u) u
    (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  exact e.substitute (fun _ h => Or.inl h) d _ hd

theorem attach (e : Program O) (u : List RealCode) :
    ∃ f : Program (withStem O u), ∀ G V, f.canonical G V ↔ e.canonical (attachRows u G) V := by
  obtain ⟨f, hf⟩ := e.attach_run u
  exact ⟨f, fun G V => by simp only [canonical, reports, hf]⟩

end Packet.Program
end Positive_Trees
