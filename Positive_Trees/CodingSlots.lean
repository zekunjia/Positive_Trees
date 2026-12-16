module

public import Positive_Trees.BoundedUse
public import Positive_Trees.Halting

@[expose] public section

namespace Positive_Trees.BoundedUse

/-- Every weak truth-table degree above the halting degree occurs in the interval [L,N]. -/
def FullCone (L N : RealCode) : Prop :=
  ∀ A : RealCode, wtt halting A → ∃ X : RealCode,
    (∀ i, L i = true → X i = true) ∧ (∀ i, X i = true → N i = true) ∧ SameWttDegree X A

/-- An infinite subset of N ∖ L, weak truth-table reducible to K, whose increasing
enumeration has a computable upper bound. -/
def Slots (L N : RealCode) : Prop :=
  ∃ W : RealCode, (∀ i, W i = true → N i = true ∧ L i ≠ true) ∧ wtt W halting ∧
    ∃ b : ℕ → ℕ, Computable b ∧
      ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n

end Positive_Trees.BoundedUse
