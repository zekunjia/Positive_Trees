module

public import Positive_Trees.FullRows
public import Positive_Trees.SaturationComplexity
public import Positive_Trees.DegreePadding

@[expose] public section

namespace Positive_Trees

/-- The degree of A occurs among the sets X with L ⊆ X ⊆ N. -/
def sepSpectrum (L N A : RealCode) : Prop :=
  ∃ X : RealCode, (∀ i, L i = true → X i = true) ∧
    (∀ i, X i = true → N i = true) ∧ SameDegree X A

/-- The degrees of joins of the halting set with subsets of D. -/
def profile (D A : RealCode) : Prop :=
  ∃ Y : RealCode, (∀ i, Y i = true → D i = true) ∧ SameDegree (merge halting Y) A

theorem merge_left (X Y : RealCode) : computes {tape (merge X Y)} X := by
  have self : Total {tape (merge X Y)} (fun i => (merge X Y i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  apply Nat.RecursiveIn.of_eq (self.comp (.prim (Primrec.nat_mul.comp (.const 2) .id)))
  intro i
  simp [tape, merge]

theorem merge_right (X Y : RealCode) : computes {tape (merge X Y)} Y := by
  have self : Total {tape (merge X Y)} (fun i => (merge X Y i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  apply Nat.RecursiveIn.of_eq (self.comp
    (.prim (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))))
  intro i
  simp [tape, merge, show (2*i+1) / 2 = i by omega]

theorem computes_merge {O : Tapes} {X Y : RealCode} (hx : computes O X) (hy : computes O Y) :
    computes O (merge X Y) := by
  have self : Total O (fun i => (X i).toNat) := hx
  have y : Total O (fun i => (Y i).toNat) := hy
  have div : Total O (fun i => i / 2) := .prim (Primrec.nat_div.comp .id (.const 2))
  have hp : Primrec (fun p : ℕ => if p.unpair.1 % 2 = 0 then p.unpair.2.unpair.1
      else p.unpair.2.unpair.2) := by
    have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.fst.comp .unpair) (.const 2)) (.const 0)) (Primrec.fst.comp r) (Primrec.snd.comp r)
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
    ((Total.prim .id).pair ((self.comp div).pair (y.comp div))))
  intro i
  by_cases h : i % 2 = 0 <;> simp [tape, merge, h]

end Positive_Trees
