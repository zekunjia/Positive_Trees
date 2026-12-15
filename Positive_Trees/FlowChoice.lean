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

/-- Any path through the computable tree of flow codes computes a perfect
subtree retaining the exponent and half the given cut bound. -/
theorem flow_instance_of_bound {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : Flow.Bound (unpack s) a b k) :
    ∃ z : RealCode, computes ∅ z ∧ Closed (unpack z) ∧ InfiniteTree (unpack z) ∧
      ∀ (O : Tapes) (x : RealCode), computes O x → Path (unpack z) x →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) ∧
          Flow.Bound (unpack r) a b (k+1) := by
  obtain ⟨z, hz, he⟩ := (Domain.flowMaps_of_ideal (cone_ideal ∅)).encode
    (unpack s) ⟨s, hs, rfl⟩ a b k
  refine ⟨z, hz, ?_⟩
  rw [he]
  refine ⟨Flow.codeTree_closed _ _ _ _, Flow.codeTree_infinite hc ha hab hk, ?_⟩
  intro O x hx hpath
  obtain ⟨r, hr, hd⟩ := (Domain.flowMaps_of_ideal (cone_ideal O)).decode x hx a b k
  refine ⟨r, hr, ?_⟩
  rw [hd]
  exact Flow.decodeTree_spec ha hab hpath

/-- A computable positive tree has a computable infinite tree of flow codes.
Any oracle computing a path through this second tree computes a perfect subtree
of the first. -/
theorem flow_instance_of_positive {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) (hp : Positive (unpack s)) :
    ∃ z : RealCode, computes ∅ z ∧ Closed (unpack z) ∧ InfiniteTree (unpack z) ∧
      ∀ (O : Tapes) (x : RealCode), computes O x → Path (unpack z) x →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) := by
  obtain ⟨k, hk⟩ := (positive_iff_bound _).mp hp
  obtain ⟨z, hz, ht, hi, decode⟩ := flow_instance_of_bound hs hc le_rfl le_rfl hk
  refine ⟨z, hz, ht, hi, fun O x hx hpath => ?_⟩
  obtain ⟨r, hr, hp, _⟩ := decode O x hx hpath
  exact ⟨r, hr, hp⟩

/-- Specialize the flow construction to the fixed computable tree. -/
theorem flow_instance :
    ∃ z : RealCode, computes ∅ z ∧ Closed (unpack z) ∧ InfiniteTree (unpack z) ∧
      ∀ (O : Tapes) (x : RealCode), computes O x → Path (unpack z) x →
        ∃ r, computes O r ∧ PerfectInside (unpack Small.code) (unpack r) :=
  flow_instance_of_positive Small.code_computes Small.code_closed Small.code_positive

end Positive_Trees.ChoiceTree
