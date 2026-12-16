module

public import Positive_Trees.WttSeparator

@[expose] public section

namespace Positive_Trees.Separator

open Sharp Fair

/-- Every separator of the rows attaining the support bound at a finite level
from the full-measure rows computes the halting problem. -/
theorem support_separator_computes_halting {d : ℕ} (hd : 2 ≤ d)
    {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    {X : RealCode} (hs : ∀ j, saturated d (unpack (c j)) → X j = true)
    (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) :
    computes {tape X} halting := by
  exact ((BoundedUse.uniform_support_separator hd hc ht hm ps h).at_oracle
    (X := X) ⟨hs, hx⟩).to_computes

/-- Separating the exact-threshold rows from the full-measure rows suffices. -/
theorem separator_computes_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    {X : RealCode} (he : ∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) →
      X j = true) (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) :
    computes {tape X} halting :=
  support_separator_computes_halting hd hc ht hm ps h
    (fun j hs => he j (measure_of_saturated hd (hm j) hs)) hx

/-- The exact-measure set computes the halting problem. -/
theorem endpoint_computes_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    computes {tape (endpointRows d c)} halting := by
  apply separator_computes_halting hd hc ht hm ps h (fun j => (endpointRows_spec d c j).mpr)
  intro j hj
  rw [(endpointRows_spec d c j).mp hj]
  have : 0 < d := by omega
  exact (sub_lt_self _ (by positivity)).ne

end Positive_Trees.Separator
