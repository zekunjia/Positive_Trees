module

public import Positive_Trees.ProperProtection
public import Positive_Trees.ProperInitial
public import Positive_Trees.SchedulePreservation

@[expose] public section

namespace Positive_Trees.Deficiency

theorem proper_source {M : Machine} (h : Optimal M) :
    ∃ F, ProperSource (tree M) F := by
  obtain ⟨b, G, y, _, hs, hi⟩ := Packet.scheduled_many
    (O := fun _ => ∅) (S := tree M) (d := fun _ => 0)
    (fun _ => Set.finite_empty) (fun _ => Packet.RealTapes.empty)
    (initial h) (closed M 1) (positive h 1)
  exact proper_of_scheduled (S := tree M) (k := 1) hs (fun i => by simpa using hi i)

/-- For any fixed optimal prefix-free partial computable function there is
an effectively proper, uniformly incompressible tree with one accumulation
path. Its oracle, also after joining almost every fair real, cannot compute
a uniformly incompressible tree with infinitely many accumulation paths
or any perfect tree of random paths. -/
theorem exists_protected {U : Word → Part Word} (h : OptimalFunction U) :
    ∃ F, Protected U F := by
  obtain ⟨M, hm, graph⟩ := h.graph
  obtain ⟨F, hf⟩ := proper_source hm
  exact ⟨F, protected_of_source graph hf⟩

theorem exists_optimal_protected :
    ∃ (U : Word → Part Word) (F : RealCode), OptimalFunction U ∧ Protected U F := by
  obtain ⟨U, hu⟩ := exists_optimal_function
  obtain ⟨F, hf⟩ := exists_protected hu
  exact ⟨U, F, hu, hf⟩

/-- The computable tree for deficiency two itself witnesses failure of
the perfect subtree principle in a countable ideal satisfying P⁻. -/
theorem separation {M : Machine} (h : Optimal M) :
    ∃ (J : Set RealCode) (z : RealCode), J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J ∧
      z ∈ J ∧ computes ∅ z ∧ unpack z = tree M 1 ∧ Closed (unpack z) ∧
      (∀ n, 3 * 2^n ≤ 4 * width (unpack z) n) ∧
      ∀ r ∈ J, ¬ PerfectInside (unpack z) (unpack r) := by
  obtain ⟨c, hc, eq⟩ := computable_trees h.computable
  have hz : computes ∅ (c 1) := (computes_empty_iff _).mpr (hc.comp (.const 1) .id)
  have step : Step (fun d O => Packet.RealTapes O ∧ Packet.invariant (tree M 1) d O) := by
    refine ⟨⟨Packet.RealTapes.empty, initial h 1⟩, fun _ _ hi => ⟨hi.1, Packet.idle hi.2⟩, ?_⟩
    intro d O ho hi T ht hp
    obtain ⟨g, hg, he⟩ := Packet.extension _ d O ho hi.1 hi.2 T ht hp
    exact ⟨g, hg, hi.1.adjoin g, he⟩
  have exclude (d O) (hi : Packet.RealTapes O ∧ Packet.invariant (tree M 1) d O) :
      ∀ r ∈ cone O, ¬ PerfectInside (unpack (c 1)) (unpack r) := by
    rw [eq]
    exact Packet.excludes hi.2
  obtain ⟨J, hj, hi, hm, mem, no⟩ := separation_witness_of_step step _ hz exclude
  have ht : Closed (unpack (c 1)) := (eq 1).symm ▸ closed M 1
  have hp : Positive (unpack (c 1)) := (eq 1).symm ▸ positive h 1
  refine ⟨J, c 1, hj, hi, hm, ?_, mem, hz, eq 1, ht, by rw [eq]; exact bound h 1, no⟩
  intro all
  obtain ⟨r, hr, inside⟩ := all _ mem ht hp
  exact no r hr inside

end Positive_Trees.Deficiency
