module

public import Positive_Trees.Translations
public import Positive_Trees.BadFormula
public import Positive_Trees.Ideal

@[expose] public section

namespace Positive_Trees
namespace Translations

theorem computes_translate {O : Tapes} {g : RealCode} (hg : computes O g) (w : Word) :
    computes O (translate w g) := by
  let accept (n : ℕ) :=
    if n.unpair.1 < w.length then (w.getD n.unpair.1 false).toNat else n.unpair.2
  have ha : Primrec accept := by
    have l := Primrec.fst.comp Primrec.unpair
    exact Primrec.ite (Primrec.nat_lt.comp l (.const w.length))
      ((Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp (.const w) l))
      (Primrec.snd.comp Primrec.unpair)
  have get : Total O (fun n => (g n).toNat) := hg
  have shift := get.comp (Total.left.pair (Total.prim
    (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (.const w.length))))
  apply Nat.RecursiveIn.of_eq ((Total.prim ha).comp (Total.right.pair shift))
  intro n
  by_cases h : n.unpair.2 < w.length
  · simp [tape, translate, prepend, accept, h, List.getD_eq_getElem?_getD]
  · simp [tape, translate, prepend, row, accept, h]

variable {W : Tree} {C : ℕ → Tree}

/-- There exists a single sequence of distinct paths through `W` that computes such a
sequence for each positive tree in the given family, with a separate reduction per tree. -/
theorem master (hw : Closed W) (hp : Positive W) (hc : ∀ k, Closed (C k))
    (hpos : ∀ k, Positive (C k)) :
    ∃ g, ArraySolution W g ∧ ∀ k, ∃ z, computes {tape g} z ∧ ArraySolution (C k) z := by
  obtain ⟨g,hg,ans⟩ := exists_arrays hw hp hc hpos
  refine ⟨g,hg,fun k => ?_⟩
  obtain ⟨w,hw⟩ := ans k
  exact ⟨_,computes_translate (.oracle _ (Set.mem_singleton _)) w,hw⟩

end Translations

namespace Packet

/-- The stated forcing hypothesis yields a countable Turing ideal with the sequence
principle for positive trees but neither the perfect subtree principle for those
trees nor the one-path principle for the finite cut bound. -/
theorem separation_of_nonforcing (h : Nonforcing (unpack Small.code)) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J ∧
      ¬ PPlus J ∧ ¬ (Domain.fromCodes J).One DimPos := by
  obtain ⟨J,count,ideal,minus,neg⟩ := separation (extension_of_nonforcing h)
  refine ⟨J,count,ideal,minus,neg,fun hp => neg hp.forget,fun one => ?_⟩
  have hclass := Domain.ideal_classification ideal
  have dim := hclass.2.1.mpr (hclass.2.2.2.mp one)
  exact neg ((Domain.fromCodes_plain J).mp dim.measure_direct)

end Packet
end Positive_Trees
