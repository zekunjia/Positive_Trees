module

public import Positive_Trees.FlowCode
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace Positive_Trees.Flow

theorem readBits_prim : Primrec₂ readBits :=
  (Primrec.list_getD false).of_eq fun _ _ => List.getD_eq_getElem?_getD

private theorem pow_prim : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem grid_prim (k : ℕ) : Primrec (grid k) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (.const k)
    (Primrec.nat_mul.comp (.const 2) .id)) (.const 4)

private theorem exponent_prim (a b : ℕ) : Primrec (exponent a b) :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const a) .id) (.const b)) (.const 1)) (.const b)

private theorem cap_prim (a b k : ℕ) : Primrec (cap a b k) :=
  pow_prim.comp (.const 2) (Primrec.nat_sub.comp
    ((grid_prim k).comp Primrec.list_length)
    ((exponent_prim a b).comp Primrec.list_length))

private theorem bitPos_prim : Primrec₂ bitPos :=
  (Primrec₂.natPair.comp (Primrec.encode.comp .fst) .snd).to₂

theorem endpoint_prim (k : ℕ) : Primrec (endpoint k) :=
  Primrec.nat_max.comp Primrec.list_length
    (bitPos_prim.comp .id (Primrec.nat_add.comp
      ((grid_prim k).comp Primrec.list_length) (.const 1)))

private theorem testBit_prim : Primrec₂ Nat.testBit := by
  have hp : PrimrecPred (fun p : ℕ × ℕ => p.1 / 2 ^ p.2 % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.nat_div.comp .fst (pow_prim.comp (.const 2) .snd)) (.const 2)) (.const 1)
  exact hp.decide.to₂.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

private theorem fits_prim (k : ℕ) :
    PrimrecRel (fun p : Word × Word => fits (readBits p.1) k p.2) := by
  have digit : PrimrecRel (fun i : ℕ => fun u : (Word × Word) × ℕ =>
      u.2.testBit i = readBits u.1.1 (bitPos u.1.2 i)) :=
    Primrec.eq.comp (testBit_prim.comp (Primrec.snd.comp .snd) .fst)
      (readBits_prim.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
        (bitPos_prim.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) .fst))
  have bound : Primrec (fun u : (Word × Word) × ℕ =>
      grid k u.1.2.length + 1) :=
    Primrec.nat_add.comp ((grid_prim k).comp
      (Primrec.list_length.comp (Primrec.snd.comp .fst))) (.const 1)
  apply (digit.forall_mem_list.comp (Primrec.list_range.comp bound) .id).primrecRel.of_eq
  intro p z
  exact ⟨fun h i => h i.val (List.mem_range.mpr i.isLt),
    fun h i hi => h ⟨i, List.mem_range.mp hi⟩⟩

theorem coefficient_prim (a b k : ℕ) :
    Primrec₂ (fun w σ : Word => coefficient (readBits w) a b k σ) := by
  let p : Word × Word → ℕ → Prop := fun u => fits (readBits u.1) k u.2
  let _ : DecidableRel p := fun u => inferInstanceAs (DecidablePred (fits (readBits u.1) k u.2))
  exact (Primrec.nat_findGreatest (p := p) ((cap_prim a b k).comp .snd) (fits_prim k)).to₂

theorem coefficient_seg (p : RealCode) (a b k : ℕ) (σ : Word) :
    coefficient (readBits (seg p (endpoint k σ))) a b k σ = coefficient p a b k σ := by
  have heq (z : ℕ) :
      fits (readBits (seg p (endpoint k σ))) k σ z ↔ fits p k σ z := by
    unfold fits
    apply forall_congr'
    intro i
    have hi : bitPos σ i < bitPos σ (grid k σ.length + 1) := Nat.pair_lt_pair_right _ i.isLt
    have hlt : bitPos σ i < (seg p (endpoint k σ)).length := by
      rw [seg_length]
      exact Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
    rw [readBits, List.getElem?_eq_getElem hlt]
    simp [seg]
  unfold coefficient
  apply Nat.findGreatest_eq_iff.mpr
  simp only [heq]
  exact Nat.findGreatest_eq_iff.mp rfl

end Positive_Trees.Flow
