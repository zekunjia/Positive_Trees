module

public import Positive_Trees.Missed
public import Positive_Trees.StemTransfer
public import Positive_Trees.StemStart
public import Positive_Trees.StemGeneric

/-! A single sequence preserves all the given invariants. Iterating the one-invariant
case yields a countable Turing ideal satisfying P⁻ but not P. -/

@[expose] public section
namespace Positive_Trees

/-- One sequence through a positive tree can preserve countably many
invariants, each for its own finite set of oracles and its own depth. -/
theorem Packet.extension_many {S : ℕ → Tree} {d : ℕ → ℕ} {O : ℕ → Tapes}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i))
    {T : Tree} (ht : Closed T) (hp : Positive T) :
    ∃ G, ArraySolution T G ∧
      ∀ i, Packet.invariant (S i) (d i + 1) (insert (tape G) (O i)) := by
  obtain ⟨p,hp',hs⟩ := Stem.initial_many ho hr hi ht hp
  refine Stem.generic_many ho p hp' (fun q hq => (hs q hq).1) ?_
  intro i e q hq hf
  have hr' := withStem_real (hr i) q.stem
  have hi' := (hs q hq).2 i
  have hb : Stem.frame.Ensures q (fun G => e.bad (S i) (d i) G) :=
    ⟨_,hf,fun G => (Packet.Program.obstruction_spec (S i) (d i) e G).mp⟩
  have hc := hb.imp (fun G h => ((Packet.Program.bad_iff (S i) (d i) e G).mp h).2)
  obtain ⟨a,ha,E,hE,hV⟩ := e.transfer_step q hr' hi' (hc.imp fun _ h => h.1)
  exact Packet.cannot_pass ha hE hV (hc.imp fun _ h => h.2)

/-- For every target tree, adjoining a suitable sequence of distinct paths
through any positive tree preserves the invariant at the next depth. -/
theorem Packet.extension (S : Tree) : Packet.Extension S := by
  intro d O ho hr hi T ht hp
  obtain ⟨G,hg,hn⟩ := Packet.extension_many (O := fun _ => O) (S := fun _ => S)
    (d := fun _ => d) (fun _ => ho) (fun _ => hr) (fun _ => hi) ht hp
  exact ⟨G,hg,hn 0⟩

/-- One fixed computable tree occupying at least three quarters of every
level has no perfect subtree coded in this countable ideal satisfying P⁻. -/
theorem exists_pminus_witness :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J ∧
      Small.code ∈ J ∧ computes ∅ Small.code ∧ Closed (unpack Small.code) ∧
      (∀ n, 3 * 2^n ≤ 4 * width (unpack Small.code) n) ∧
      ∀ r ∈ J, ¬ PerfectInside (unpack Small.code) (unpack r) := by
  obtain ⟨J,hc,hi,hm,hs,hx⟩ := Packet.separation_witness (Packet.extension _)
  refine ⟨J,hc,hi,hm,?_,hs,Small.code_computes,Small.code_closed,Small.code_bound,hx⟩
  intro h
  obtain ⟨r,hr,hp⟩ := h _ hs Small.code_closed Small.code_positive
  exact hx r hr hp

/-- A countable Turing ideal satisfies the sequence principle for all positive
trees in the ideal but fails the perfect subtree principle. -/
theorem exists_pminus_not_pplain :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J :=
  Packet.separation (Packet.extension _)

end Positive_Trees
