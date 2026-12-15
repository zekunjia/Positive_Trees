module

public import Positive_Trees.Ideal
public import Positive_Trees.Small

@[expose] public section

namespace Positive_Trees.ChoiceTree

private theorem cone_ideal (O : Tapes) : IsIdeal (cone O) := by
  intro _ _ hs _ hx
  apply Nat.RecursiveIn.subst hx
  rintro _ ⟨y, hy, rfl⟩
  exact hs hy

/-- A computable positive tree has a computable infinite tree of flow codes.
Any oracle computing a path through this second tree computes a perfect subtree
of the first. -/
theorem flow_instance_of_positive {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) (hp : Positive (unpack s)) :
    ∃ z : RealCode, computes ∅ z ∧ Closed (unpack z) ∧ InfiniteTree (unpack z) ∧
      ∀ (O : Tapes) (x : RealCode), computes O x → Path (unpack z) x →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) := by
  obtain ⟨k, hk⟩ := (positive_iff_bound _).mp hp
  obtain ⟨z, hz, he⟩ := (Domain.flowMaps_of_ideal (cone_ideal ∅)).encode
    (unpack s) ⟨s, hs, rfl⟩ 1 1 k
  refine ⟨z, hz, ?_⟩
  rw [he]
  refine ⟨Flow.codeTree_closed _ _ _ _, Flow.codeTree_infinite hc le_rfl le_rfl hk, ?_⟩
  intro O x hx hpath
  obtain ⟨r, hr, hd⟩ := (Domain.flowMaps_of_ideal (cone_ideal O)).decode x hx 1 1 k
  exact ⟨r, hr, hd.symm ▸ (Flow.decodeTree_spec le_rfl le_rfl hpath).1⟩

theorem flow_instance :
    ∃ z : RealCode, computes ∅ z ∧ Closed (unpack z) ∧ InfiniteTree (unpack z) ∧
      ∀ (O : Tapes) (x : RealCode), computes O x → Path (unpack z) x →
        ∃ r, computes O r ∧ PerfectInside (unpack Small.code) (unpack r) :=
  flow_instance_of_positive Small.code_computes Small.code_closed Small.code_positive

end Positive_Trees.ChoiceTree
