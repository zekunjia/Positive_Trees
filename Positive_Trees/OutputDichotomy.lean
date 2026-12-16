module

public import Positive_Trees.SparseNull
public import Positive_Trees.BlockParity

public section

namespace Positive_Trees.BoundedUse

open Fair MeasureTheory

/-- A total truth-table surjection makes every real weak truth-table reducible
to some separator. -/
theorem UniformTruthTable.outputs {L N : RealCode} (h : UniformTruthTable L N) :
    wttOutputs L N = Set.univ := by
  obtain ⟨u,hu,f,hf,h⟩ := h
  apply Set.eq_univ_of_forall
  intro Y
  obtain ⟨X,hl,hn,he⟩ := h Y
  refine ⟨X,hl,hn,u,hu,_,hf.partrec,?_⟩
  rintro _ rfl j
  exact Part.mem_some_iff.mpr (he j).symm

/-- For any L ⊆ N, one total truth-table procedure maps [L,N] onto Cantor space
if the free positions have an infinite subset with computably bounded enumeration.
Otherwise even all weak truth-table outputs together are null and meagre. -/
theorem wttOutputs_dichotomy {L N : RealCode} (hl : ∀ i, L i = true → N i = true) :
    (HasBoundedSubset L N ∧ UniformTruthTable L N ∧ wttOutputs L N = Set.univ) ∨
    (¬ HasBoundedSubset L N ∧ μ (wttOutputs L N) = 0 ∧ IsMeagre (wttOutputs L N)) := by
  by_cases h : HasBoundedSubset L N
  · have ht := h.parity hl
    exact Or.inl ⟨h,ht,ht.outputs⟩
  · exact Or.inr ⟨h,wttOutputs_null_meagre h⟩

/-- Weak truth-table coverage of Cantor space by separator outputs is equivalent
to a single total truth-table surjection, without effectiveness assumptions on L,N. -/
theorem wttOutputs_eq_univ_iff {L N : RealCode} (hl : ∀ i, L i = true → N i = true) :
    wttOutputs L N = Set.univ ↔ UniformTruthTable L N := by
  refine ⟨fun hu => ?_, UniformTruthTable.outputs⟩
  rcases wttOutputs_dichotomy hl with ⟨_,ht,_⟩ | ⟨_,hz,_⟩
  · exact ht
  · simp [hu] at hz

end Positive_Trees.BoundedUse
