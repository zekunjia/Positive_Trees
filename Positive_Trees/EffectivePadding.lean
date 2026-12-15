module

public import Positive_Trees.Classification
public import Positive_Trees.Relative

@[expose] public section

namespace Positive_Trees

namespace Padding

open Encodable

def word (n : ℕ) : Word := (decode n).getD []

private theorem pr_word : Primrec word :=
  Primrec.option_getD.comp .decode (.const [])

theorem pr_project : Primrec project := by
  let indices (s : Word) := List.range ((s.length + 2) / 4)
  have hi : Primrec indices := Primrec.list_range.comp
    (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.list_length (.const 2)) (.const 4))
  have pick : Primrec₂ (fun (s : Word) (i : ℕ) => s.getD (4*i+1) false) :=
    ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 4) Primrec.snd))).to₂
  apply (Primrec.list_map hi pick).of_eq
  intro s
  apply List.ext_getElem
  · simp [indices, project]
  · intro i hi _
    simp only [List.length_map, indices, List.length_range] at hi
    simp [List.getD_eq_getElem?_getD, indices, project,
      List.getElem?_eq_getElem (show 4*i+1 < s.length by omega)]

def zeros (s : Word) : Bool :=
  (List.range s.length).all fun i => if i % 4 = 3 then !(s.getD i false) else true

private theorem pr_zeros : Primrec zeros := by
  apply Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
  change Primrec (fun p : Word × ℕ => if p.2 % 4 = 3 then !(p.1.getD p.2 false) else true)
  exact Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp Primrec.snd (.const 4)) (.const 3))
    ((Primrec.dom_bool Bool.not).comp ((Primrec.list_getD false).comp Primrec.fst Primrec.snd))
    (.const true)

private theorem zeros_spec (s : Word) :
    zeros s = true ↔ ∀ i : ℕ, ∀ hi : i < s.length, i % 4 = 3 → s[i] = false := by
  simp only [zeros, List.all_eq_true, List.mem_range]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  by_cases z : i % 4 = 3 <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, z]

def code (z : RealCode) : RealCode := fun n =>
  if zeros (word n) then z (encode (project (word n))) else false

theorem unpack_code (z : RealCode) : unpack (code z) = pad (unpack z) := by
  funext s
  have hw : word (encode s) = s := by simp [word, encodek]
  simp [unpack, code, hw, pad, zeros_spec, and_comm]

private def combine (n : ℕ) : ℕ := if n.unpair.1 = 1 then n.unpair.2 else 0

private theorem pr_combine : Primrec combine :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 1))
    (Primrec.snd.comp Primrec.unpair) (.const 0)

variable {O : Tapes} {z : RealCode}

theorem code_computes (hz : computes O z) : computes O (code z) := by
  have read : Total O (fun n => (z n).toNat) := hz
  have check := Total.prim (O := O) ((Primrec.dom_bool Bool.toNat).comp (pr_zeros.comp pr_word))
  have query := read.comp (Total.prim (Primrec.encode.comp (pr_project.comp pr_word)))
  apply Nat.RecursiveIn.of_eq ((Total.prim pr_combine).comp (check.pair query))
  intro n
  unfold tape
  cases h : zeros (word n) <;> simp [code, combine, h]

theorem projectPath_computes (hz : computes O z) : computes O (projectPath z) := by
  have read : Total O (fun n => (z n).toNat) := hz
  exact read.comp (Total.prim (Primrec.succ.comp (Primrec.nat_mul.comp (.const 4) .id)))

end Padding

theorem Domain.paddingMaps_of_ideal {J : Set RealCode} (hj : IsIdeal J) :
    (fromCodes J).PaddingMaps := by
  have self (x : RealCode) : computes (tape '' {x}) x :=
    Nat.RecursiveIn.oracle _ ⟨x, rfl, rfl⟩
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨Padding.code z, ?_, Padding.unpack_code z⟩
    exact hj {z} (Set.finite_singleton z) (Set.singleton_subset_iff.mpr hz)
      (Padding.code_computes (self z))
  · intro x hx
    exact hj {x} (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
      (Padding.projectPath_computes (self x))

end Positive_Trees
