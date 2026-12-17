module

public import Positive_Trees.RCAClassification

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M] (S : Set (Set M))

/-- Closure of the set part under existential number quantification. -/
def Projection : Prop :=
  ∀ P : M → M → Prop, Coded S (fun z => P (p₁ z) (p₂ z)) →
    Coded S (fun i => ∃ t, P i t)

def Pruned (T : M → Prop) : Prop :=
  ∀ x, T x → T (2*x) ∨ T (2*x+1)

def ExactAt (a b k : M) : Prop :=
  ∀ T, Coded S T → Tree T → CutTest S T a b k →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ CutTest S R a b k

def PrunedExactAt (a b k : M) : Prop :=
  ∀ T, Coded S T → Tree T → Pruned T → CutTest S T a b k →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ CutTest S R a b k

end Positive_Trees.RCA
