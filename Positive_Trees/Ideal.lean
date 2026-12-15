module

public import Positive_Trees.EffectiveTests
public import Positive_Trees.EffectivePadding
public import Positive_Trees.Queries

@[expose] public section
namespace Positive_Trees.Domain

open Flow Encodable

variable {J : Set RealCode}

theorem flowMaps_of_ideal (hj : IsIdeal J) : (fromCodes J).FlowMaps := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩ a b k
    apply hj.of_test hz (Primrec.succ.comp Primrec.list_length) (codeTree_prim a b k)
    intro s
    have same (σ : Word) (h : endpoint k σ ≤ s.length) :
        (seg z (s.length+1)).getD (Encodable.encode σ) false = z (Encodable.encode σ) := by
      have lt := Nat.lt_succ_of_le ((encode_le_endpoint k σ).trans h)
      have lt' : Encodable.encode σ < (seg z (s.length+1)).length := by simpa
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt',Option.getD_some]
      exact seg_get lt
    constructor
    · intro trial
      exact ⟨trial.root, fun σ h hT => trial.zero σ h (by rwa [same σ h]),trial.law⟩
    · intro trial
      exact ⟨trial.root, fun σ h hT => trial.zero σ h (by rwa [same σ h] at hT),trial.law⟩
  · intro p hp a b k
    have test : PrimrecRel (fun w σ : Word => 0 < coefficient (readBits w) a b k σ) :=
      Primrec.nat_lt.comp (.const 0) (coefficient_prim a b k)
    apply hj.of_test hp (endpoint_prim k) test
    intro σ
    rw [coefficient_seg]
    exact Iff.rfl

theorem stable_of_ideal (hj : IsIdeal J) : (fromCodes J).Stable :=
  ⟨extraction_of_ideal hj, paddingMaps_of_ideal hj, flowMaps_of_ideal hj⟩

/-- In every Turing ideal, each of the four principles for trees with a positive
finite cut bound is equivalent to weak König’s lemma in that ideal. -/
theorem ideal_classification (hj : IsIdeal J) :
    ((fromCodes J).Plus DimPos ↔ (fromCodes J).WKL) ∧
    ((fromCodes J).Plain DimPos ↔ (fromCodes J).WKL) ∧
    ((fromCodes J).Minus DimPos ↔ (fromCodes J).WKL) ∧
    ((fromCodes J).One DimPos ↔ (fromCodes J).WKL) :=
  classification (stable_of_ideal hj)

/-- In a Turing ideal, retaining the exponent and half the cut bound for every
coded input is equivalent to weak König's lemma in the ideal. -/
theorem ideal_preserve_bound_iff (hj : IsIdeal J) :
    (∀ T, (fromCodes J).trees T → Closed T → ∀ a b k, 1 ≤ a → a ≤ b →
      Bound T a b k → ∃ R, (fromCodes J).trees R ∧ PerfectInside T R ∧ Bound R a b (k+1)) ↔
    (fromCodes J).WKL := by
  constructor
  · intro keep
    apply (ideal_classification hj).1.mp
    rintro T ht hc ⟨a,b,k,ha,hab,hb⟩
    obtain ⟨R,hr,hi,hR⟩ := keep T ht hc a b k ha hab hb
    exact ⟨R,hr,hi,a,b,k+1,ha,hab,hR⟩
  · intro w T ht hc a b k ha hab hb
    exact w.preserve_bound (flowMaps_of_ideal hj) ht hc ha hab hb

/-- For a Turing ideal, any of the three sequence or subtree principles for the finite
cut bound implies all three corresponding principles for positive measure. -/
theorem ideal_comparison (hj : IsIdeal J)
    (h : (fromCodes J).Plus DimPos ∨ (fromCodes J).Plain DimPos ∨ (fromCodes J).Minus DimPos) :
    PPlus J ∧ PPlain J ∧ PMinus J := by
  obtain ⟨u,v,w⟩ := dimension_implies_measure (stable_of_ideal hj) h
  exact ⟨(fromCodes_plus J).mp u,(fromCodes_plain J).mp v,(fromCodes_minus J).mp w⟩

end Positive_Trees.Domain
