module

public import Positive_Trees.JumpComplexity

public section

namespace Positive_Trees

theorem pi02_forall {Z : RealCode} (h : IsPi02 Z) :
    ∃ f, Total {tape halting} f ∧ ∀ i, Z i = true ↔ ∀ j, f (Nat.pair i j) ≠ 0 := by
  classical
  obtain ⟨R, hr, he⟩ := h
  let Y : RealCode := fun p => decide (∃ s, R p.unpair.1 p.unpair.2 s = true)
  have hb : Computable₂ (fun p s : ℕ => R p.unpair.1 p.unpair.2 s) :=
    hr.comp ((((Primrec.fst.comp .unpair).to_comp).comp .fst).pair
      ((((Primrec.snd.comp .unpair).to_comp).comp .fst).pair .snd))
  have hy : computes {tape halting} Y := computes_of_ce
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) hb fun p => by simp [Y]
  exact ⟨fun p => (Y p).toNat, hy, fun i => by simp [Y, he]⟩

private theorem forall_index {Z : RealCode} {f : ℕ → ℕ} (hf : Total {tape halting} f)
    (hz : ∀ i, Z i = true ↔ ∀ j, f (Nat.pair i j) ≠ 0) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Z i = !(oracleJump halting (g i)) := by
  obtain ⟨g, hg, hs⟩ := jump_complete (Nat.RecursiveIn.rfind hf)
  refine ⟨g, hg, fun i => Bool.eq_iff_iff.mpr ?_⟩
  rw [hz, Bool.not_eq_true', ← Bool.not_eq_true, ← hs]
  let b (n : ℕ) := decide (f (Nat.pair i n) = 0)
  change _ ↔ ¬(Nat.rfind b).Dom
  rw [Nat.rfind_dom]
  constructor
  · rintro h ⟨n, hn, _⟩
    exact h n (of_decide_eq_true hn.2)
  · intro h n hn
    exact h ⟨n, ⟨trivial, decide_eq_true hn⟩, fun _ => trivial⟩

theorem pi02_of_forall {Z : RealCode} {f : ℕ → ℕ} (hf : Total {tape halting} f)
    (hz : ∀ i, Z i = true ↔ ∀ j, f (Nat.pair i j) ≠ 0) : IsPi02 Z := by
  obtain ⟨g, hg, hs⟩ := forall_index hf hz
  obtain ⟨R, hr, he⟩ := jump_complement_pi02
  refine ⟨fun i j s => R (g i) j s, hr.comp ((hg.comp .fst).pair .snd).to_comp, fun i => ?_⟩
  rw [hs]
  exact he (g i)

theorem pi02_of_halting {Z : RealCode} (h : computes {tape halting} Z) : IsPi02 Z := by
  have hz : Total {tape halting} (fun i => (Z i).toNat) := h
  exact pi02_of_forall (hz.comp .left) fun i => by simp

/-- Every Π⁰₂ set is decided by one complemented query to the second jump. -/
theorem pi02_index {Z : RealCode} (h : IsPi02 Z) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Z i = !(oracleJump halting (g i)) := by
  obtain ⟨f, hf, hz⟩ := pi02_forall h
  exact forall_index hf hz

theorem pi02_le_jump {Z : RealCode} (h : IsPi02 Z) :
    computes {tape (oracleJump halting)} Z := by
  obtain ⟨g, hg, hs⟩ := pi02_index h
  have ht : Total {tape (oracleJump halting)} (fun i => (oracleJump halting i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hp : Primrec (fun n : ℕ => if n = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (ht.comp (.prim hg)))
  intro i
  cases hi : oracleJump halting (g i) <;> simp [hs, tape, hi]

end Positive_Trees
