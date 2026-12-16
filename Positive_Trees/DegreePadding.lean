module

public import Positive_Trees.EndpointDegrees
public import Positive_Trees.JumpComplexity

public section

namespace Positive_Trees

private def merge (X Y : RealCode) (i : ℕ) := if i % 2 = 0 then X (i / 2) else Y (i / 2)

private theorem merge_pi02 {X Y : RealCode} (hx : IsPi02 X) (hy : IsPi02 Y) :
    IsPi02 (merge X Y) := by
  obtain ⟨R, hr, hs⟩ := hx
  obtain ⟨S, ht, hu⟩ := hy
  refine ⟨fun i j t => if i % 2 = 0 then R (i/2) j t else S (i/2) j t, ?_, fun i => ?_⟩
  · have test : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.1 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0)
    have sub : Computable (fun p : ℕ × ℕ × ℕ => (p.1 / 2, p.2)) :=
      (Primrec.pair (Primrec.nat_div.comp .fst (.const 2)) .snd).to_comp
    apply (Computable.cond test.decide.to_comp (hr.comp sub) (ht.comp sub)).of_eq
    intro p
    simp only [Bool.cond_decide]
  · by_cases h : i % 2 = 0 <;> simp [merge, h, hs, hu]

private theorem merge_computes {X Y : RealCode} (hy : computes {tape X} Y) :
    computes {tape X} (merge X Y) := by
  have self : Total {tape X} (fun i => (X i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have y : Total {tape X} (fun i => (Y i).toNat) := hy
  have div : Total {tape X} (fun i => i / 2) := .prim (Primrec.nat_div.comp .id (.const 2))
  have hp : Primrec (fun p : ℕ => if p.unpair.1 % 2 = 0 then p.unpair.2.unpair.1
      else p.unpair.2.unpair.2) := by
    have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.fst.comp .unpair) (.const 2)) (.const 0)) (Primrec.fst.comp r) (Primrec.snd.comp r)
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
    ((Total.prim .id).pair ((self.comp div).pair (y.comp div))))
  intro i
  by_cases h : i % 2 = 0 <;> simp [tape, merge, h]

/-- Adjoining the halting set on the even indices of the first component
and all even indices to the second preserves the degree of the difference. -/
theorem pad_difference {P B : RealCode} (hp : IsPi02 P) (hb : IsPi02 B) :
    ∃ P' B' : RealCode, IsPi02 P' ∧ IsPi02 B' ∧ computes {tape P'} halting ∧
      SameDegree (fun i => P' i && !(B' i)) (fun i => P i && !(B i)) ∧
      (computes {tape halting} P → SameDegree P' halting) := by
  let X := merge halting P
  have hx : computes {tape X} halting := by
    have self : Total {tape X} (fun i => (X i).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    apply Nat.RecursiveIn.of_eq (self.comp (.prim (Primrec.nat_mul.comp (.const 2) .id)))
    intro i
    simp [tape, X, merge]
  have all : IsPi02 (fun _ => true) :=
    ⟨fun _ _ _ => true, .const true, by simp⟩
  refine ⟨X, merge (fun _ => true) B, merge_pi02 halting_pi02 hp, merge_pi02 all hb,
    hx, Separator.join_degree ?_ ?_, fun h => ⟨hx, merge_computes h⟩⟩
  · apply Nat.RecursiveIn.of_eq (Total.const 0)
    intro j
    simp [tape, merge]
  · intro j
    simp [X, merge, show (2*j + 1) / 2 = j by omega]

end Positive_Trees
