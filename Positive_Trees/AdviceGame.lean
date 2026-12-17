module

public import Positive_Trees.CompactGame

@[expose] public section

namespace Positive_Trees.CompactGame

open Fair MeasureTheory List

def Admissible (ε : ℝ) (E : Eval) (q : Query) (K : Set RealCode) : Prop :=
  IsCompact K ∧ 1 - ε ≤ μ.real K ∧ ∀ x ∈ K, (E q x).Dom

/-- A public simulation on finite words. Successful trials persist on extensions. -/
structure Simulation (E : Eval) where
  sim : Query → Word → Option ℕ
  prim : Primrec₂ sim
  mono {q : Query} {v w : Word} {b : ℕ} : v <+: w → sim q v = some b → sim q w = some b
  spec (q : Query) (x : RealCode) (b : ℕ) : b ∈ E q x ↔ ∃ n, sim q (seg x n) = some b

abbrev BackArthur := Query × List ℕ → Part (Option ℕ)

/-- A winning play tree for fixed initial input and advice. At an internal node
Nimue forbids one reply and every other reply must lead to a winning subtree. -/
inductive BackWin (k : ℕ) (E : Eval) (a : BackArthur) (q : Query)
    (K : Set RealCode) : List ℕ → Prop where
  | done {h : List ℕ} {b : ℕ} (stop : some b ∈ a (q,h)) (legal : Reply E q K b) :
      BackWin k E a q K h
  | ask {h : List ℕ} (query : none ∈ a (q,h)) (i : Fin k)
      (next : ∀ j : Fin k, j ≠ i → BackWin k E a q K (j.val :: h)) :
      BackWin k E a q K h

def ProbToError (ε : ℝ) (k : ℕ) (E : Eval) : Prop :=
  ∃ a : BackArthur, Partrec a ∧ ∀ q K, Admissible ε E q K → BackWin k E a q K []

end Positive_Trees.CompactGame
