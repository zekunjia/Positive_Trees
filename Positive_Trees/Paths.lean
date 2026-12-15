module

public import Positive_Trees.Basic

@[expose] public section

namespace Positive_Trees

open List

theorem seg_mono (x : RealCode) {n m : ℕ} (h : n ≤ m) : seg x n <+: seg x m := by
  apply List.prefix_iff_getElem.mpr
  exact ⟨by simpa only [seg_length] using h, by intros; simp [seg]⟩

def chain (f : Word → Word) (s : Word) : ℕ → Word
  | 0 => s
  | n+1 => f (chain f s n)

def limitBits (u : ℕ → Word) : RealCode :=
  fun i => (u (i+1))[i]?.getD false

theorem chain_limit {T : Tree} (hc : Closed T) {s : Word} (hs : T s)
    {f : Word → Word} (step : ∀ t, T t → T (f t) ∧ t <+: f t ∧ t.length < (f t).length) :
    Path T (limitBits (chain f s)) ∧
    ∀ n, chain f s n = seg (limitBits (chain f s)) (chain f s n).length := by
  let u := chain f s
  have ht : ∀ n, T (u n) := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact (step _ ih).1
  have grows : ∀ n, n ≤ (u n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (step _ (ht n)).2.2)
  have mono : ∀ i j, i ≤ j → u i <+: u j := by
    intro i j h
    induction h with
    | refl => exact List.prefix_refl _
    | step h ih => exact ih.trans (step _ (ht _)).2.1
  have eqn : ∀ n, u n = seg (limitBits u) (u n).length := by
    intro n
    apply List.ext_getElem (by simp)
    intro i hi _
    have hj : i < (u (i+1)).length := grows _
    simp only [seg, List.getElem_ofFn, limitBits, List.getElem?_eq_getElem hj,
      Option.getD_some]
    rcases le_total n (i+1) with h | h
    · exact (mono _ _ h).getElem hi
    · exact ((mono _ _ h).getElem hj).symm
  refine ⟨fun n => hc (t := u n) ?_ (ht n), eqn⟩
  exact (seg_mono _ (grows n)).trans
    (eqn n ▸ List.prefix_refl _ : seg (limitBits u) (u n).length <+: u n)

def Live (T : Tree) (s : Word) : Prop :=
  ∀ n, ∃ t, T t ∧ s <+: t ∧ n ≤ t.length

theorem Live.branch {T : Tree} {s : Word} (h : Live T s) :
    Live T (s ++ [false]) ∨ Live T (s ++ [true]) := by
  by_contra! he
  unfold Live at he
  push Not at he
  obtain ⟨⟨m,hm⟩,n,hn⟩ := he
  obtain ⟨t,ht,hs,hl⟩ := h (max (s.length+1) (max m n))
  obtain ⟨v,rfl⟩ := hs
  cases v with
  | nil => simp at hl; omega
  | cons b v =>
    have hp : s ++ [b] <+: s ++ b :: v := ⟨v, by simp⟩
    cases b
    · exact (hm _ ht hp).not_ge (by omega)
    · exact (hn _ ht hp).not_ge (by omega)

theorem infinite_path {T : Tree} (hc : Closed T) (inf : InfiniteTree T) :
    ∃ x, Path T x := by
  classical
  let f : Word → Word := fun s =>
    if Live T (s ++ [false]) then s ++ [false] else s ++ [true]
  have hroot : Live T [] := by
    intro n
    obtain ⟨t,ht,eq⟩ := inf n
    exact ⟨t,ht,by simp,eq.ge⟩
  have cl : Closed (Live T) := by
    intro s t hp h n
    obtain ⟨u,hu,hp',hl⟩ := h n
    exact ⟨u,hu,hp.trans hp',hl⟩
  have step : ∀ t, Live T t → Live T (f t) ∧ t <+: f t ∧ t.length < (f t).length := by
    intro t ht
    dsimp [f]
    split
    next h => exact ⟨h, prefix_append _ _, by simp⟩
    next h => exact ⟨ht.branch.resolve_left h, prefix_append _ _, by simp⟩
  refine ⟨limitBits (chain f []), fun n => ?_⟩
  obtain ⟨t,ht,hp,_⟩ := (chain_limit cl hroot step).1 n 0
  exact hc hp ht

open Classical in
noncomputable def fork (T : Tree) (s : Word) : Word :=
  let w := fun n => (Encodable.decode (α := Word) n).getD []
  let p := fun n => s <+: w n ∧ T (w n ++ [false]) ∧ T (w n ++ [true])
  if h : ∃ n, p n then w (Nat.find h) else []

theorem fork_spec {T : Tree} (h : Perfect T) {s : Word} (hs : T s) :
    s <+: fork T s ∧ T (fork T s ++ [false]) ∧ T (fork T s ++ [true]) := by
  classical
  let w := fun n => (Encodable.decode (α := Word) n).getD []
  have hex : ∃ n, s <+: w n ∧ T (w n ++ [false]) ∧ T (w n ++ [true]) := by
    obtain ⟨t,hp,hl,hr⟩ := h.2.2 s hs
    exact ⟨Encodable.encode t, by simpa [w, Encodable.encodek] using And.intro hp (And.intro hl hr)⟩
  unfold fork
  dsimp only
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

noncomputable def leftStep (T : Tree) (s : Word) : Word := fork T s ++ [false]

noncomputable def side (T : Tree) (i : ℕ) : Word :=
  fork T (chain (leftStep T) [] i) ++ [true]

noncomputable def pathTable (T : Tree) : RealCode := fun n =>
  limitBits (chain (leftStep T) (side T n.unpair.1)) n.unpair.2

theorem incompatible {s t : Word} (hl : s ++ [false] <+: t) (hr : s ++ [true] <+: t) :
    False := by
  rcases prefix_or_prefix_of_prefix hl hr with h | h <;>
    simp only [List.prefix_append_right_inj, List.cons_prefix_cons] at h <;> simp at h

theorem pathTable_solution {T : Tree} (h : Perfect T) : ArraySolution T (pathTable T) := by
  let f := leftStep T
  let a := chain f []
  have step : ∀ s, T s → T (f s) ∧ s <+: f s ∧ s.length < (f s).length := by
    intro s hs
    have hr := fork_spec h hs
    exact ⟨hr.2.1, prefix_append_of_prefix hr.1, by
      have hl := hr.1.length_le
      simpa only [f,leftStep,length_append,length_singleton] using Nat.lt_succ_of_le hl⟩
  have ha : ∀ n, T (a n) := by
    intro n
    induction n with
    | zero => exact h.1
    | succ n ih => exact (step _ ih).1
  have tail : ∀ i j, i ≤ j → a i <+: a j := by
    intro i j hij
    induction hij with
    | refl => exact prefix_refl _
    | step _ ih => exact ih.trans (step _ (ha _)).2.1
  have hrow : ∀ i, row (pathTable T) i = limitBits (chain f (side T i)) := by
    intro i
    funext r
    simp only [pathTable,row,Nat.unpair_pair,f]
  have includes : ∀ i, side T i = seg (row (pathTable T) i) (side T i).length := by
    intro i
    rw [hrow]
    exact (chain_limit h.2.1 (fork_spec h (ha i)).2.2 step).2 0
  have sep : ∀ i j, i < j → row (pathTable T) i ≠ row (pathTable T) j := by
    intro i j hij eq
    have pre : a (i+1) <+: side T j :=
      (tail (i+1) j hij).trans (prefix_append_of_prefix (fork_spec h (ha j)).1)
    have same : side T i <+: side T j := by
      have le : (side T i).length ≤ (side T j).length := by
        have hl := pre.length_le
        change (fork T (a i) ++ [false]).length ≤ _ at hl
        simpa only [side, a, f, length_append, length_singleton] using hl
      have left := includes i
      rw [eq] at left
      exact left.symm ▸ (show seg (row (pathTable T) j) (side T i).length <+: side T j from by
        conv => rhs; rw [includes j]
        exact seg_mono _ le)
    exact incompatible pre same
  constructor
  · intro i
    rw [hrow]
    exact (chain_limit h.2.1 (fork_spec h (ha i)).2.2 step).1
  · intro i j eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact (sep _ _ lt eq).elim
    · exact e
    · exact (sep _ _ gt eq.symm).elim

end Positive_Trees
