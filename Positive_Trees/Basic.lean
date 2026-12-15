module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Logic.Equiv.List

@[expose] public section

open List

namespace Positive_Trees

abbrev Word := List Bool
abbrev RealCode := ℕ → Bool
abbrev Tree := Word → Prop

def seg (x : RealCode) (n : ℕ) : Word := List.ofFn fun i : Fin n => x i

def row (g : RealCode) (j r : ℕ) : Bool := g (Nat.pair j r)

def unpack (z : RealCode) : Tree := fun s => z (Encodable.encode s) = true

def Closed (T : Tree) : Prop := ∀ ⦃s t : Word⦄, s <+: t → T t → T s

def InfiniteTree (T : Tree) : Prop := ∀ n : ℕ, ∃ s, T s ∧ s.length = n

def Path (T : Tree) (x : RealCode) : Prop := ∀ n, T (seg x n)

def ArraySolution (T : Tree) (g : RealCode) : Prop :=
  (∀ i, Path T (row g i)) ∧ Function.Injective (row g)

def Perfect (R : Tree) : Prop :=
  R [] ∧ Closed R ∧
    ∀ s, R s → ∃ t, s <+: t ∧ R (t ++ [false]) ∧ R (t ++ [true])

def PerfectInside (T R : Tree) : Prop :=
  (∀ s, R s → T s) ∧ Perfect R

noncomputable def width (T : Tree) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n → Bool => T (List.ofFn f)).card

def Positive (T : Tree) : Prop := ∃ k : ℕ, ∀ n : ℕ, 2^n ≤ 2^k * width T n

theorem Positive.infinite {T : Tree} (h : Positive T) : InfiniteTree T := by
  classical
  obtain ⟨k,hk⟩ := h
  intro n
  have hw : 0 < width T n := by
    by_contra! he
    have hz := hk n
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at hz
    exact (Nat.pow_pos (by decide : 0 < 2)).not_ge hz
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hw
  exact ⟨List.ofFn f, (Finset.mem_filter.mp hf).2, List.length_ofFn⟩

@[simp] theorem seg_length (x : RealCode) (n : ℕ) : (seg x n).length = n :=
  List.length_ofFn

structure Scheduled (T : Tree) (g y : RealCode) (l : ℕ → ℕ) : Prop where
  increasing : StrictMono l
  paths : ∀ i, Path T (row g i)
  agrees : ∀ i r, r < l i → row g i r = y r
  leaves : ∀ i, ∃ r < l (i+1), row g i r ≠ y r

theorem Scheduled.solution {T : Tree} {g y : RealCode} {l : ℕ → ℕ}
    (h : Scheduled T g y l) : ArraySolution T g := by
  have sep : ∀ i j, i < j → row g i ≠ row g j := by
    intro i j hij eq
    obtain ⟨r,hr,ne⟩ := h.leaves i
    exact ne ((congrFun eq r).trans (h.agrees j r (hr.trans_le (h.increasing.monotone hij))))
  refine ⟨h.paths, fun {i j} eq => ?_⟩
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (sep i j hlt eq).elim
  · exact he
  · exact (sep j i hgt eq.symm).elim

end Positive_Trees
