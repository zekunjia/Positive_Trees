module

public import Positive_Trees.EndpointHalting

@[expose] public section

namespace Positive_Trees.Separator

open Fair Sharp

/-- The rows of measure one. -/
noncomputable def fullRows (c : ℕ → RealCode) : RealCode := by
  classical
  exact fun j => decide (μ.real {x | Path (unpack (c j)) x} = 1)

theorem flip {O : Tapes} {y : RealCode} (hy : computes O y) :
    computes O (fun i => !(y i)) := by
  have hn : Primrec (fun i : ℕ => if i = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  apply Nat.RecursiveIn.of_eq ((Total.prim hn).comp
    (show Total O (fun i => (y i).toNat) from hy))
  intro i
  cases h : y i <;> simp [tape, h]

/-- The indices of nonfull rows compute the halting set. -/
theorem nonfull_computes_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    computes {tape (fun j => !(fullRows c j))} halting := by
  have : 0 < d := by omega
  have ht' : 1 - 1 / (d : ℝ) < 1 := sub_lt_self _ (by positivity)
  apply separator_computes_halting hd hc ht hm ps h
  · intro j hj
    simp only [fullRows, hj, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ht'.ne
  · intro j hj
    simpa [fullRows] using hj

/-- In every covered family at the uniform threshold, the full-measure indices
have exactly the degree of the halting problem. -/
theorem full_rows_equiv_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    computes {tape (fullRows c)} halting ∧ computes {tape halting} (fullRows c) := by
  classical
  constructor
  · apply Nat.RecursiveIn.subst (nonfull_computes_halting hd hc ht hm ps h)
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact flip (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
  · obtain ⟨a, ha⟩ := presentation hc
    have he : Computable₂ (fun j t => decide (seen a 0 j t)) :=
      ((seen_prim a).comp ((Primrec.const 0).pair Primrec.id)).decide.to_comp
    have hn : computes {tape halting} (fun j => !(fullRows c j)) := by
      refine computes_of_ce (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) he ?_
      intro j
      simpa [fullRows] using nonfull_iff ha ht j 0
    simpa using flip hn

/-- Both threshold measure and full measure occur infinitely often. -/
theorem exact_and_full_infinite {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    {j | μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ)}.Infinite ∧
      {j | μ.real {x | Path (unpack (c j)) x} = 1}.Infinite := by
  refine ⟨(endpoint_rows_infinite hd hc ht hm ps h).1, ?_⟩
  have hp := pa_of_halting (full_rows_equiv_halting hd hc ht hm ps h).1
  simpa [fullRows] using infinite_fibers_of_pa hp true

/-- Infinitely many rows attain the support bound at some finite level. -/
theorem saturated_infinite {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    {j | saturated d (unpack (c j))}.Infinite := by
  classical
  let X : RealCode := fun j => decide (saturated d (unpack (c j)))
  have hk : computes {tape X} halting := by
    apply support_separator_computes_halting hd hc ht hm ps h
    · simp [X]
    · intro j hj
      have : 0 < d := by omega
      rw [measure_of_saturated hd (hm j) (of_decide_eq_true hj)]
      exact (sub_lt_self _ (by positivity)).ne
  simpa [X] using infinite_fibers_of_pa (pa_of_halting hk) true

end Positive_Trees.Separator
