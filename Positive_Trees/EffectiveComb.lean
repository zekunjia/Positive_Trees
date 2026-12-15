module

public import Positive_Trees.Comb
public import Positive_Trees.Queries

@[expose] public section

namespace Positive_Trees.Comb

private def use (s : Word) : ℕ := Nat.pair s.length s.length + 1

private theorem use_prim : Primrec use :=
  Primrec.succ.comp (Primrec₂.natPair.comp Primrec.list_length Primrec.list_length)

private def check (w s : Word) : Prop :=
  ∃ j ∈ List.range (s.length + 1), ∀ i ∈ List.range s.length,
    w.getD (Nat.pair j i) false = s.getD i false

private theorem check_prim : PrimrecRel check := by
  have digit : PrimrecRel (fun i : ℕ => fun p : ℕ × Word × Word =>
      p.2.1.getD (Nat.pair p.1 i) false = p.2.2.getD i false) :=
    Primrec.eq.comp
      ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp .snd))
        (Primrec₂.natPair.comp (Primrec.fst.comp .snd) .fst))
      ((Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.snd.comp .snd)) .fst)
  have one : PrimrecRel (fun j : ℕ => fun p : Word × Word =>
      ∀ i ∈ List.range p.2.length, p.1.getD (Nat.pair j i) false = p.2.getD i false) :=
    (digit.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp .snd))) .id).primrecRel
  exact (one.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp .snd))) .id).primrecRel

private theorem check_iff {T : Tree} {g y : RealCode} {l : ℕ → ℕ}
    (h : Scheduled T g y l) (s : Word) : check (seg g (use s)) s ↔ tree g s := by
  rw [finite_test h (grows h s.length)]
  unfold check
  simp only [List.mem_range, Nat.lt_succ_iff]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have read (i : ℕ) (hi : i < s.length) :
      (seg g (use s)).getD (Nat.pair j i) false = row g j i := by
    have bound : Nat.pair j i < use s := by
      have h₁ := Nat.pair_lt_pair_right j hi
      unfold use
      rcases hj.eq_or_lt with rfl | hlt
      · omega
      · have := Nat.pair_lt_pair_left s.length hlt
        omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using bound)]
    exact seg_get bound
  constructor
  · intro he
    apply List.ext_getElem (seg_length _ _)
    intro i hi hs
    simpa only [read i hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
      Option.getD_some, seg_get hs] using he i hs
  · intro he i hi
    rw [read i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact (seg_get (x := row g j) hi).symm.trans (List.IsPrefix.getElem
      (show seg (row g j) s.length <+: s by rw [he])
      (by simpa using hi))

/-- The array alone computes its tree of prefixes; neither the limit path nor the
sequence of prescribed lengths is needed as an oracle. -/
theorem tree_computes {T : Tree} {g y : RealCode} {l : ℕ → ℕ}
    (h : Scheduled T g y l) :
    ∃ r, computes {tape g} r ∧ unpack r = tree g :=
  compute_tree (x := g) (.oracle _ (Set.mem_singleton _)) use_prim check_prim (check_iff h)

end Positive_Trees.Comb
