module

public import Positive_Trees.BoundedUse
public import Positive_Trees.FairMeasure

@[expose] public section

namespace Positive_Trees.BoundedUse

/-- The outputs weak truth-table computable from some X with L ⊆ X ⊆ N. -/
def wttOutputs (L N : RealCode) : Set RealCode :=
  {Y | ∃ X : RealCode, (∀ i, L i = true → X i = true) ∧
    (∀ i, X i = true → N i = true) ∧ wtt Y X}

/-- Some infinite subset of N ∖ L has a computably bounded increasing enumeration. -/
def HasBoundedSubset (L N : RealCode) : Prop :=
  ∃ W : RealCode, (∀ i, W i = true → N i = true ∧ L i ≠ true) ∧
    ∃ b : ℕ → ℕ, Computable b ∧
      ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n

/-- A single total truth-table procedure maps the separators onto Cantor space. -/
def UniformTruthTable (L N : RealCode) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧ ∃ f : ℕ × Word → Bool, Computable f ∧
    ∀ Y : RealCode, ∃ X : RealCode, (∀ i, L i = true → X i = true) ∧
      (∀ i, X i = true → N i = true) ∧ ∀ j, f (j, seg X (u j)) = Y j

abbrev PrefixDecoder := {u : ℕ → ℕ // Computable u} × {f : ℕ × Word → Part Word // Partrec f}

/-- Outputs whose every prefix is decoded from the same separator by p. -/
def decoderRange (L N : RealCode) (p : PrefixDecoder) : Set RealCode :=
  {Y | ∃ X : RealCode, (∀ i, L i = true → X i = true) ∧ (∀ i, X i = true → N i = true) ∧
    ∀ n, seg Y n ∈ p.2.val (n, seg X (p.1.val n))}

end Positive_Trees.BoundedUse
