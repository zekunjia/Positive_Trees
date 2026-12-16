module

public import Positive_Trees.VariableBits
public import Positive_Trees.Variation
public import Positive_Trees.SlotCoding
public import Positive_Trees.SparseRows
public import Positive_Trees.WttJoint
public import Positive_Trees.SeparatorDegrees
public import Positive_Trees.Spectrum

public section

namespace Positive_Trees.BoundedUse

open Translations Fair Sharp Separator

/-- Without bounded coding positions, the parameters Y for which the degree
of K ⊕ Y occurs are meagre in Cantor space. -/
theorem meagre_parameters {L N : RealCode} (hn : ¬ Slots L N) :
    IsMeagre (parameters L N) := by
  by_contra h
  apply hn
  obtain ⟨s,p,q,hp⟩ := cylinder_pair h
  refine ⟨varies s p, ?_, variation_wtt s p (fun y i => (hp y i).1), ?_⟩
  · intro i hi
    obtain ⟨y,hy⟩ := (varies_spec s p i).mp hi
    have a := (hp y i).2
    have b := (hp (fun _ => false) i).2
    refine ⟨?_, fun hl => hy ((a.1 hl).trans (b.1 hl).symm)⟩
    by_contra hN
    exact hy (Bool.eq_iff_iff.mpr ⟨fun e => (hN (a.2.1 e)).elim,
      fun e => (hN (b.2.1 e)).elim⟩)
  · exact variable_bound s q (fun y => output p (prepend s y))
      (fun y i => (hp y i).2.2.2) (fun i => (varies_spec s p i).mpr)

/-- Full weak truth-table cone coverage forces bounded coding positions. -/
theorem FullCone.slots {L N : RealCode} (h : FullCone L N) : Slots L N := by
  by_contra hn
  apply not_isMeagre_of_isOpen isOpen_univ (Set.univ_nonempty (α := RealCode))
  refine (meagre_parameters hn).mono ?_
  exact fun y _ => h (merge halting y)
    (wtt.of_reindex (Primrec.nat_mul.comp (.const 2) .id).to_comp (fun j => by simp [merge]))

/-- For any L between the saturated and nonfull rows, the weak truth-table spectrum
of [L,N] is the cone above K exactly when the free positions admit bounded coding. -/
theorem separator_cone_iff {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    (L : RealCode) (hi : ∀ i, saturatedRows d c i = true → L i = true)
    (hl : ∀ i, L i = true → (!(fullRows c i)) = true) :
    FullCone L (fun i => !(fullRows c i)) ↔ Slots L (fun i => !(fullRows c i)) := by
  refine ⟨FullCone.slots, fun hs => hs.fullCone hl
    ((complement _).trans (full_rows_wtt hd hc ht hm ps h).1) ?_⟩
  intro X hX hN
  apply (uniform_support_separator hd hc ht hm ps h).at_oracle
  exact ⟨fun i hi' => hX i (hi i ((saturatedRows_spec d c i).mpr hi')),
    fun i hv => by simpa [fullRows] using hN i hv⟩

/-- With one extractor, exact/full separators can realize the full Turing cone
above K but omit weak truth-table degrees above K. -/
theorem turing_not_wtt_cone {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p) ∧
      (∀ A, sepSpectrum (endpointRows d c) (fun i => !(fullRows c i)) A ↔
        computes {tape A} halting) ∧
      ¬ FullCone (endpointRows d c) (fun i => !(fullRows c i)) := by
  obtain ⟨c,hc,ht,hm,mid,ns,p,he⟩ := sparse_rows hd hp
  have cov : ∀ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) →
      ∃ q ∈ [p], ComputesDNC d y q := fun y h => ⟨p, by simp, he y h⟩
  refine ⟨c,hc,ht,hm,⟨p,he⟩,fun A => ?_,?_⟩
  · have eq := separator_degree_iff hd hc ht hm [p] cov A
    rw [and_iff_left (fun hf => (mid hf).elim)] at eq
    simpa [sepSpectrum, endpointRows, fullRows] using eq
  · intro h
    obtain ⟨W, hw, _, hb⟩ := h.slots
    exact ns ⟨W,hw,hb⟩

end Positive_Trees.BoundedUse
