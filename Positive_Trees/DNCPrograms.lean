module

public import Positive_Trees.PADefs
public import Positive_Trees.FrameBridge

@[expose] public section

namespace Positive_Trees

/-- With the table as its sole oracle, the program computes a total DNC
function taking values below `d`. -/
def ComputesDNC (d : ℕ) (y : RealCode) (p : Packet.Program ∅) : Prop :=
  ∃ f : ℕ → ℕ, FiniteDNC d f ∧ ∀ e, f e ∈ Packet.Program.run y p e

end Positive_Trees
