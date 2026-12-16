module

public import Positive_Trees.Basic
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Positive_Trees

/-- The set represented by `Z` has a computable ∀∃ definition. -/
def IsPi02 (Z : RealCode) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → Bool, Computable (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    ∀ i, Z i = true ↔ ∀ j, ∃ s, R i j s = true

end Positive_Trees
