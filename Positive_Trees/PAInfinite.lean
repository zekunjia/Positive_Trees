module

public import Positive_Trees.FiniteDNC

public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec.Code

/-- Both bits occur infinitely often in every real of PA degree. -/
theorem infinite_fibers_of_pa {E : RealCode} (h : PADegree {tape E}) (b : Bool) :
    {j | E j = b}.Infinite := by
  intro hfin
  obtain ⟨m, hm⟩ := hfin.bddAbove
  have he : Primrec E := by
    apply ((Primrec.list_getD (!b)).comp (.const (seg E (m+1))) .id).of_eq
    intro j
    by_cases hj : j < m+1
    · simp [seg, -List.ofFn_succ, List.getD_eq_getElem?_getD, hj]
    have hne : E j ≠ b := fun hb => hj (Nat.lt_succ_of_le (hm hb))
    simpa [seg, List.getD_eq_getElem?_getD, hj] using (Bool.eq_not_of_ne hne).symm
  have ht : Nat.Partrec (tape E) :=
    .of_primrec (Primrec.nat_iff.mp ((Primrec.dom_bool Bool.toNat).comp he))
  obtain ⟨f, hf, hd⟩ := (pa_iff_finite_dnc _ (d := 2) le_rfl).mp h
  have hp := Nat.RecursiveIn.partrec_of_oracle (O := {tape E})
    (fun g hg => (Set.mem_singleton_iff.mp hg).symm ▸ ht) hf
  obtain ⟨c, hc⟩ := exists_code.mp hp
  apply hd.2 (encode c)
  rw [ofNat_encode, hc]
  exact Part.mem_some _

end Positive_Trees
