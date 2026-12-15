module

public import Positive_Trees.Reservoir
public import Positive_Trees.CommonSection

@[expose] public section
namespace Positive_Trees

open MeasureTheory

inductive Mixture where
  | leaf {B : Type} [Fintype B] [Nonempty B] (K : B → Set RealCode)
  | node (f : ℕ → Mixture)

namespace Mixture

abbrev Class := Set (Set RealCode)

def All (P : Class) : Mixture → Prop
  | leaf K => ∀ i, K i ∈ P
  | node f => ∀ n, All P (f n)

open Classical in
noncomputable def count {B : Type} [Fintype B] (P : Class) (K : B → Set RealCode) :=
  (Finset.univ.filter (fun i => K i ∈ P)).card

def many (P : Class) (r : ℕ) : Mixture → Prop
  | @leaf B _ _ K => Fintype.card B ≤ r * count P K
  | node f => ∀ j : ℕ, ∃ n ≥ j, many P r (f n)

def frequent (M : Mixture) (P : Class) : Prop := ∃ r, many P r M

end Mixture
end Positive_Trees
