module

public import Positive_Trees.Comb

@[expose] public section

namespace Positive_Trees.Packet.Program

/-- The first disagreement occurs in the scheduled interval for row `j`. -/
def departs (b j : ℕ) (x y : RealCode) : Prop :=
  seg x (Comb.schedule b j) = seg y (Comb.schedule b j) ∧
  seg x (Comb.schedule b (j+1)) ≠ seg y (Comb.schedule b (j+1))

end Positive_Trees.Packet.Program
