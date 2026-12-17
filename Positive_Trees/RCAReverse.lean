module

public import Positive_Trees.RCAReverseDecode
public import Positive_Trees.RCAReverseLoss
public import Positive_Trees.RCAReverseLower

@[expose] public section

namespace Positive_Trees.RCA

open Reverse

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- At every nontrivial fixed exponent and bound, exact preservation on
pruned inputs suffices for closure under existential number projection. -/
theorem exact_reversal (r : ModelsRCA0 S) {a b k : M} (ha : 1 ≤ a) (hab : a ≤ b)
    (nontriv : a < b ∨ 0 < k) (h : PrunedExactAt S a b k) : Projection S := by
  let _ : Model M := r.model
  intro P dp
  obtain ⟨u,lab⟩ := labeling (P := P) a b k dp
  have iff := cutTest_iff (a := a) (b := b) (k := k) r (T := Tr u) lab.coded lab.tree
  obtain ⟨R,dr,sub,pr,br⟩ :=
    h _ lab.coded lab.tree lab.pruned (iff.mpr (lab.bound ⟨ha,hab⟩))
  exact decode lab ⟨ha,hab⟩ nontriv dr sub pr
    (lab.live ⟨ha,hab⟩ dr sub pr ((cutTest_iff r dr pr.1).mp br))

/-- At exponent one, it already suffices to preserve the half bound on pruned
trees with exactly 2^n + n + 1 nodes at every level n + 1. -/
theorem half_width_reversal (r : ModelsRCA0 S)
    (h : ∀ T, Coded S T → Tree T → Pruned T → CutTest S T 1 1 1 →
      (∀ n, ∃ c, Counts T (n+1) c ∧ get c 1 = E n + (n+1)) →
      ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ CutTest S R 1 1 1) :
    Projection S := by
  let _ : Model M := r.model
  intro P dp
  obtain ⟨u,lab⟩ := labeling (P := P) (1 : M) 1 1 dp
  have iff := cutTest_iff (a := 1) (b := 1) (k := 1) r (T := Tr u) lab.coded lab.tree
  obtain ⟨R,dr,sub,pr,br⟩ :=
    h _ lab.coded lab.tree lab.pruned (iff.mpr (lab.bound ⟨le_rfl,le_rfl⟩)) lab.half_width
  exact decode lab ⟨le_rfl,le_rfl⟩ (.inr zero_lt_one) dr sub pr
    (lab.live ⟨le_rfl,le_rfl⟩ dr sub pr ((cutTest_iff r dr pr.1).mp br))

end Positive_Trees.RCA
