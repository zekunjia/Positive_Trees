module

public import Positive_Trees.PAFamily
public import Positive_Trees.FairMeasure

@[expose] public section

namespace Positive_Trees

open Denumerable Nat.Partrec Nat.Partrec.Code DNCFamily Fair MeasureTheory

/-- A block row has the threshold measure exactly when a block is excluded. -/
theorem block_measure (r e : ℕ) :
    μ.real {x | Path (unpack (codes r e)) x} = 1 - 1 / ((2^r : ℕ) : ℝ) ↔
      ∃ v < 2^r, v ∈ eval (ofNat Code e) e := by
  constructor
  · intro hm
    by_contra h
    have he : {x | Path (unpack (codes r e)) x} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact (path_iff r e x).mpr fun hv => h ⟨_, block_lt x r, hv⟩
    rw [he, probReal_univ] at hm
    exact (sub_lt_self (1 : ℝ) (by positivity : 0 < 1 / ((2^r : ℕ) : ℝ))).ne hm.symm
  · rintro ⟨v, hv, he⟩
    have hs : {x | Path (unpack (codes r e)) x} = (cylinder (seg (digits r v) r))ᶜ := by
      ext x
      rw [Set.mem_ofPred_eq, path_iff, Set.mem_compl_iff, mem_seg, seg_eq_iff, ← block_eq,
        block_digits hv]
      exact not_congr ⟨fun hx => Part.mem_unique hx he, fun hx => hx.symm ▸ he⟩
    rw [hs, probReal_compl_eq_one_sub (cylinder_clopen _).isClosed.measurableSet,
      cylinder_mass, seg_length, Nat.cast_pow, Nat.cast_ofNat]

end Positive_Trees
