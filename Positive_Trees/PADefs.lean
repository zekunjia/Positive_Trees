module

public import Mathlib.Computability.PartrecCode
public import Positive_Trees.Oracles

@[expose] public section

namespace Positive_Trees

/-- An oracle of PA degree computes a path through every infinite computable binary tree. -/
def PADegree (O : Tapes) : Prop :=
  ∀ s : RealCode, computes ∅ s → Closed (unpack s) → InfiniteTree (unpack s) →
    ∃ x, computes O x ∧ Path (unpack s) x

/-- A diagonally noncomputable function taking values strictly below d. -/
def FiniteDNC (d : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ e, f e < d) ∧ ∀ e, f e ∉ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) e

end Positive_Trees
