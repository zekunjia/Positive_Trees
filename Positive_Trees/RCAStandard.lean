module

public import Positive_Trees.RCANumbers
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat

@[expose] public section

namespace Positive_Trees.RCA

def natGet (c : ℕ) : ℕ → ℕ
  | 0 => (Nat.unpair c).1
  | i+1 => natGet (Nat.unpair c).2 i

def natPut (c : ℕ) : ℕ → ℕ → ℕ
  | 0, v => Nat.pair v (Nat.unpair c).2
  | i+1, v => Nat.pair (Nat.unpair c).1 (natPut (Nat.unpair c).2 i v)

private theorem natGet_put (c i v j : ℕ) :
    natGet (natPut c i v) j = if j = i then v else natGet c j := by
  induction i generalizing c j <;> cases j <;> simp_all [natGet, natPut]

/-- Standard arithmetic, coding finite tables by nested pairs of natural numbers. -/
@[instance_reducible] def natArithmetic : Arithmetic ℕ where
  toCommSemiring := inferInstance
  toLinearOrder := inferInstance
  toIsStrictOrderedRing := inferInstance
  toCanonicallyOrderedAdd := inferInstance
  toSuccAddOrder := inferInstance
  toSub := inferInstance
  toOrderedSub := inferInstance
  toDiv := inferInstance
  E n := 2^n
  ht := Nat.log2
  ceil a b n := (a*n + (b-1)) / b
  pair := Nat.pair
  p₁ c := (Nat.unpair c).1
  p₂ c := (Nat.unpair c).2
  get := natGet
  put := natPut
  E_zero := rfl
  E_succ n := pow_succ' 2 n
  E_add := pow_add 2
  E_mono _ _ := Nat.pow_lt_pow_right (by decide)
  lt_E _ := Nat.lt_two_pow_self
  ht_iff hx := Nat.log2_eq_iff hx.ne'
  le_div_iff_mul_le := Nat.le_div_iff_mul_le
  ceil_le hb := by rw [Nat.div_le_iff_le_mul_add_pred hb, Nat.add_le_add_iff_right]
  p₁_pair x y := by simp
  p₂_pair x y := by simp
  pair_p := Nat.pair_unpair
  get_put c i v := by simp [natGet_put]
  get_put_ne c i v j h := by simp [natGet_put, h]

end Positive_Trees.RCA
