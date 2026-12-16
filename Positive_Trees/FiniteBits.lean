module

public import Positive_Trees.Spectrum

public section

namespace Positive_Trees

theorem finite_computes {Z : RealCode} (h : {i | Z i = true}.Finite) {O : Tapes} :
    computes O Z := by
  obtain ⟨n, hn⟩ := h.bddAbove
  have hp : Primrec (fun i => ((seg Z (n+1)).getD i false).toNat) :=
    (Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp (.const _) .id)
  apply Nat.RecursiveIn.of_eq (Total.prim hp)
  intro i
  by_cases hi : i < n + 1
  · simp [tape, seg, -List.ofFn_succ, List.getD_eq_getElem?_getD, hi]
  have hz : Z i ≠ true := fun ht => hi (Nat.lt_succ_of_le (hn ht))
  simp [tape, seg, -List.ofFn_succ, List.getD_eq_getElem?_getD, hi, hz]

theorem lift_computation {O : Tapes} {X : RealCode} {f : PF} (hx : computes O X)
    (hf : Nat.RecursiveIn {tape X} f) : Nat.RecursiveIn O f := by
  apply Nat.RecursiveIn.subst hf
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact hx

end Positive_Trees
