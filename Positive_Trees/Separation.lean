module

public import Positive_Trees.Missed
public import Positive_Trees.StemTransfer
public import Positive_Trees.StemStart
public import Positive_Trees.StemGeneric

@[expose] public section
namespace Positive_Trees

/-- For every target tree, adjoining a suitable sequence of distinct paths
through any positive tree preserves the invariant at the next depth. -/
theorem Packet.extension (S : Tree) : Packet.Extension S := by
  intro d O ho hr hi T ht hp
  obtain ⟨p,hp',hs⟩ := Stem.initial ho hr hi ht hp
  refine Stem.generic ho p hp' (fun q hq => (hs q hq).1) ?_
  intro e q hq hf
  obtain ⟨_,_,hr',hi'⟩ := hs q hq
  have hb : Stem.frame.Ensures q (fun G => e.bad S d G) :=
    ⟨_,hf,fun G => (Packet.Program.obstruction_spec S d e G).mp⟩
  have hc := hb.imp (fun G h => ((Packet.Program.bad_iff S d e G).mp h).2)
  obtain ⟨a,ha,E,hE,hV⟩ := e.transfer_step q hr' hi' (hc.imp fun _ h => h.1)
  exact Packet.cannot_pass ha hE hV (hc.imp fun _ h => h.2)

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
