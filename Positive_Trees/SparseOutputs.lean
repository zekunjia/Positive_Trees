module

public import Positive_Trees.OutputDichotomy
public import Positive_Trees.SeparatorCone

public section

namespace Positive_Trees.BoundedUse

open Fair Sharp Separator MeasureTheory

/-- If a separator has the weak truth-table degree of K ⊕ Y, it weak truth-table computes Y. -/
theorem parameters_subset_outputs (L N : RealCode) : parameters L N ⊆ wttOutputs L N := by
  rintro Y ⟨X,hl,hn,_,hr⟩
  have odd : wtt Y (merge halting Y) :=
    wtt.of_reindex (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)).to_comp
      fun i => by simp [merge, show (2*i+1)/2 = i by omega]
  exact ⟨X,hl,hn,odd.trans hr⟩

/-- For one covered family, exact/full separators realize the full Turing cone above K
while the reals weak truth-table computable from them form a null meagre set. -/
theorem sparse_separator_outputs {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p) ∧
      {j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x} ∧
        μ.real {x | Path (unpack (c j)) x} < 1}.Infinite ∧
      (∀ A, sepSpectrum (endpointRows d c) (fun i => !(fullRows c i)) A ↔
        computes {tape A} halting) ∧
      μ (wttOutputs (endpointRows d c) (fun i => !(fullRows c i))) = 0 ∧
      IsMeagre (wttOutputs (endpointRows d c) (fun i => !(fullRows c i))) := by
  obtain ⟨c,hc,ht,hm,mid,hs,p,he⟩ := sparse_rows hd hp
  have cov : ∀ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) →
      ∃ q ∈ [p], ComputesDNC d y q := fun y h => ⟨p, by simp, he y h⟩
  refine ⟨c,hc,ht,hm,⟨p,he⟩,mid,fun A => ?_,wttOutputs_null_meagre hs⟩
  have eq := separator_degree_iff hd hc ht hm [p] cov A
  rw [and_iff_left (fun hf => (mid hf).elim)] at eq
  simpa [sepSpectrum, endpointRows, fullRows] using eq

end Positive_Trees.BoundedUse
