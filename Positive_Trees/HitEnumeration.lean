module

public import Positive_Trees.Enumeration

@[expose] public section
namespace Positive_Trees.Packet
open Encodable Small

def hits (K : Set RealCode) : Family := fun V => ∃ x ∈ K, x ∈ V

private def read (n : ℕ) : Trace × ℕ :=
  (Encodable.decode n).getD ((0,[]),0)

private def index (n : ℕ) : ℕ :=
  encode ((read n).1.2.getD (read n).2 [])

private def active (n : ℕ) : ℕ :=
  if (read n).2 < (read n).1.2.length then 1 else 0

private theorem read_prim : Primrec read :=
  Primrec.option_getD.comp .decode (.const ((0,[]),0))

private theorem index_prim : Primrec index :=
  Primrec.encode.comp ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.fst.comp read_prim)) (Primrec.snd.comp read_prim))

private theorem active_prim : Primrec active :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp read_prim)
    (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp read_prim))))
    (.const 1) (.const 0)

private def check (r : RealCode) : PF :=
  fun n => Part.some (active n * (r (index n)).toNat)

private theorem check_relative {O : Tapes} {r : RealCode} (hr : computes O r) :
    Nat.RecursiveIn O (check r) := by
  have mul : Primrec (fun n : ℕ => n.unpair.1 * n.unpair.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have a := (Primrec.nat_iff.mp active_prim).recursiveIn (O := O)
  have i := (Primrec.nat_iff.mp index_prim).recursiveIn (O := O)
  have m := (Primrec.nat_iff.mp mul).recursiveIn (O := O)
  apply (m.comp (a.pair (Nat.RecursiveIn.comp hr i))).of_eq
  intro n
  have hs (a : ℕ → ℕ) (b : ℕ) : (Part.some a <*> Part.some b) = Part.some (a b) := by
    change (pure a <*> pure b : Part ℕ) = _
    rw [pure_seq]
    rfl
  simp [check,tape,hs]

theorem hits_enumerable {O : Tapes} {r : RealCode} (hr : computes O r)
    (he : ∀ s, unpack r s → ∃ x, Path (unpack r) x ∧ x ∈ cylinder s) :
    enumerable O (hits {x | Path (unpack r) x}) := by
  refine ⟨check r, check_relative hr, fun a ha => ?_⟩
  have spec (i : ℕ) : 1 ∈ check r (encode (a,i)) ↔
      i < a.2.length ∧ unpack r (a.2.getD i []) := by
    simp only [check,active,index, read,encodek,Option.getD_some,unpack]
    split <;> cases h : r (encode (a.2.getD i [])) <;> simp_all
  constructor
  · rintro ⟨x,hx,hm⟩
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (show seg x a.1 ∈ a.2 from hm)
    refine ⟨i,(spec _).mpr ⟨hi,?_⟩⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,eq]
    exact hx _
  · rintro ⟨i,hi⟩
    obtain ⟨hl,hw⟩ := (spec i).mp hi
    have mem : a.2.getD i [] ∈ a.2 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨x,hx,hc⟩ := he _ hw
    change seg x (a.2.getD i []).length = _ at hc
    rw [ha _ mem] at hc
    exact ⟨x,hx,show seg x a.1 ∈ a.2 from hc.symm ▸ mem⟩

end Positive_Trees.Packet
