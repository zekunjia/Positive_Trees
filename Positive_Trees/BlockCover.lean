module

public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace Positive_Trees.DNCFamily

/-- If each four-valued sequence has a prefix forcing `P` on every extension,
then all sufficiently long four-valued blocks satisfy `P`. -/
theorem block_cover {P : List ℕ → Prop}
    (h : ∀ f : ℕ → ℕ, (∀ j, f j < 4) → ∃ N, ∀ v : List ℕ, N ≤ v.length →
      (∀ j < N, f j = v.getD j 0) → P v) :
    ∃ N, ∀ v : List ℕ, N ≤ v.length → (∀ j < v.length, v.getD j 0 < 4) → P v := by
  choose n hn using fun f : ℕ → Fin 4 => h (fun j => (f j).val) (fun j => (f j).isLt)
  let U (f : ℕ → Fin 4) : Set (ℕ → Fin 4) :=
    (Finset.range (n f) : Set ℕ).pi fun j => {f j}
  have ho (f) : IsOpen (U f) :=
    isOpen_set_pi (Finset.range (n f)).finite_toSet fun _ _ => isOpen_discrete _
  have hc : Set.univ ⊆ ⋃ f, U f :=
    fun f _ => Set.mem_iUnion.mpr ⟨f, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s.sup n, ?_⟩
  intro v hlen hv
  let g (j : ℕ) := Fin.ofNat 4 (v.getD j 0)
  obtain ⟨f, hf, hg⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ g))
  have hle : n f ≤ v.length := (Finset.le_sup hf).trans hlen
  refine hn f v hle ?_
  intro j hj
  have he : g j = f j := hg j (Finset.mem_range.mpr hj)
  exact (congrArg Fin.val he.symm).trans (Nat.mod_eq_of_lt (hv j (hj.trans_le hle)))

end Positive_Trees.DNCFamily
