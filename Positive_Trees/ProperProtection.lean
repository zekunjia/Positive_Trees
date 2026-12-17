module

public import Positive_Trees.ProperPrograms

@[expose] public section

namespace Positive_Trees.Deficiency

open MeasureTheory

variable {M : Machine} {U : Word → Part Word}

/-- The tree is pruned, and no program describing a node is shorter
than that node by more than a fixed constant. -/
def Incompressible (U : Word → Part Word) (T : Tree) : Prop :=
  Pruned T ∧ ∃ c, ∀ v, T v → ∀ p, v ∈ U p → v.length ≤ p.length + c

/-- The constant can depend on the individual path. -/
def PathRandom (U : Word → Part Word) (T : Tree) : Prop :=
  ∀ x, Path T x → ∃ c, ∀ n p, seg x n ∈ U p → n ≤ p.length + c

def Avoids (U : Word → Part Word) (O : Tapes) : Prop :=
  ∀ r, computes O r →
    (Incompressible U (unpack r) → (derived {x | Path (unpack r) x}).Finite) ∧
    (Perfect (unpack r) → ¬PathRandom U (unpack r))

/-- The conclusions for an oracle coding a pruned tree, expressed directly
using the given partial function on binary words. -/
structure Protected (U : Word → Part Word) (F : RealCode) : Prop where
  incompressible : Incompressible U (unpack F)
  infinite : {x | Path (unpack F) x}.Infinite
  effective : ∃ a : ℕ → ℕ, Primrec a ∧ (∀ m, ∃ N, ∀ n ≥ N, m < a n) ∧
    ∀ n, a n ≤ width (unpack F) n
  unique : ∃ y, derived {x | Path (unpack F) x} = {y}
  avoids : Avoids U {tape F}
  almost_everywhere : ∀ᵐ R ∂Fair.μ, Avoids U (insert (tape R) {tape F})

variable (graph : ∀ p v, Describes M p v ↔ v ∈ U p)
include graph

theorem incompressible_iff {T : Tree} :
    Incompressible U T ↔ Pruned T ∧ ∃ i, ∀ x, Path T x → Path (tree M i) x := by
  constructor
  · rintro ⟨h, c, hc⟩
    refine ⟨h, c, fun x hx => path_iff.mpr fun n p hp => ?_⟩
    have hs := hc _ (hx n) p ((graph p _).mp hp)
    rw [seg_length] at hs
    omega
  · rintro ⟨h, i, hi⟩
    refine ⟨h, i+1, fun v hv p hp => ?_⟩
    obtain ⟨x, hx, hm⟩ := h.2 v hv
    exact path_iff.mp (hi x hx) v.length p ((graph p _).mpr
      (by rwa [show seg x v.length = v from hm]))

theorem pathRandom_iff {T : Tree} :
    PathRandom U T ↔ ∀ x, Path T x → ∃ i, Path (tree M i) x := by
  constructor
  · intro h x hx
    obtain ⟨c, hc⟩ := h x hx
    refine ⟨c, path_iff.mpr fun n p hp => ?_⟩
    exact (hc n p ((graph p _).mp hp)).trans (Nat.le_succ _)
  · intro h x hx
    obtain ⟨i, hi⟩ := h x hx
    exact ⟨i+1, fun n p hp => path_iff.mp hi n p ((graph p _).mpr hp)⟩

theorem protected_of_source {F : RealCode} (h : ProperSource (tree M) F) :
    Protected U F := by
  have transfer {O} (ha : ProperAvoids (tree M) O) : Avoids U O := by
    intro r hr
    obtain ⟨finite, no⟩ := ha r hr
    rw [incompressible_iff graph, pathRandom_iff graph]
    exact ⟨fun hp => finite hp.1 hp.2, no⟩
  obtain ⟨i, hi⟩ := h.bounded
  exact ⟨(incompressible_iff graph).mpr ⟨h.pruned, i, fun _ hx n => hi _ (hx n)⟩,
    h.infinite, h.effective, h.unique, transfer h.avoids,
    h.almost_everywhere.mono fun _ ha => transfer ha⟩

end Positive_Trees.Deficiency
