module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Basic

@[expose] public section

open List

namespace Positive_Trees.Flow

def grid (k n : ℕ) : ℕ := k + 2 * n + 4

def exponent (a b n : ℕ) : ℕ := (a * n + b - 1) / b

def weight (a b D : ℕ) (σ : List Bool) : ℕ := 2 ^ (D - exponent a b σ.length)

def Cut (T : List Bool → Prop) (N : ℕ) (C : List (List Bool)) : Prop :=
  C.Pairwise (fun σ τ => ¬ σ <+: τ ∧ ¬ τ <+: σ) ∧
  (∀ σ ∈ C, T σ ∧ σ.length ≤ N) ∧
  (∀ τ : List Bool, T τ → τ.length = N → ∃ σ ∈ C, σ <+: τ)

def Bound (T : List Bool → Prop) (a b k : ℕ) : Prop :=
  ∀ N C, Cut T N C → 2 ^ (grid k N - k) ≤ (C.map (weight a b (grid k N))).sum

end Positive_Trees.Flow
