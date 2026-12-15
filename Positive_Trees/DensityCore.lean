module

public import Positive_Trees.Basic

@[expose] public section

namespace Positive_Trees.Density

abbrev Word := Positive_Trees.Word
abbrev Test := Word → Bool

def IsTree (T : Test) : Prop :=
  ∀ (x y : Word), T (x ++ y) = true → T x = true

def count (T : Test) (x : Word) : Nat → Nat
  | 0 => if T x then 1 else 0
  | m+1 => count T (x ++ [false]) m + count T (x ++ [true]) m

theorem count_le (T : Test) (x : Word) (m : Nat) : count T x m ≤ 2^m := by
  induction m generalizing x with
  | zero => simp [count]; split <;> decide
  | succ m ih =>
    rw [count, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

theorem count_off {T : Test} (ht : IsTree T) {x : Word} (hx : T x ≠ true)
    (m : Nat) : count T x m = 0 := by
  induction m generalizing x with
  | zero => simp [count, hx]
  | succ m ih =>
    rw [count, ih (fun h => hx (ht _ _ h)), ih (fun h => hx (ht _ _ h))]

theorem count_step {T : Test} (ht : IsTree T) (x : Word) (m : Nat) :
    count T x (m+1) ≤ count T x m * 2 := by
  induction m generalizing x with
  | zero =>
    by_cases hx : T x = true
    · simpa [show count T x 0 = 1 by simp [count, hx]] using count_le T x 1
    · rw [count_off ht hx]; exact Nat.zero_le _
  | succ m ih =>
    rw [count, count.eq_2 T x m, Nat.add_mul]
    exact Nat.add_le_add (ih _) (ih _)

def Positive (T : Test) : Prop :=
  ∃ a : Nat, ∀ n : Nat, 2^n ≤ a * count T [] n

def Good (T : Test) (p q : Nat) (x : Word) : Prop :=
  ∀ m : Nat, q * 2^m ≤ q * count T x m + p * 2^m

private theorem eventual_drop {T : Test} (ht : IsTree T) {p q : Nat}
    (hp : 0 < p) {x : Word} (h : ¬Good T p q x) :
    ∃ m : Nat, ∀ k ≥ m, q * count T x k + 2^k ≤ q * 2^k := by
  obtain ⟨m, hm⟩ := Classical.not_forall.mp h
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    have hmul : 2^m ≤ p * 2^m := by
      simpa using Nat.mul_le_mul_right (2^m) (show 1 ≤ p from hp)
    rw [Nat.add_zero]
    omega
  | succ d ih =>
    have hmul := Nat.mul_le_mul_left q (count_step ht x (m+d))
    rw [Nat.add_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.succ_eq_add_one]
    rw [← Nat.mul_assoc] at hmul
    omega

private theorem level_drop {T : Test} (ht : IsTree T) {p q : Nat}
    (hp : 0 < p) (bad : ∀ x, ¬Good T p q x) (x : Word) (n : Nat) :
    ∃ m : Nat, ∀ k ≥ m,
      q * count T x (n+k) + count T x n * 2^k ≤ q * count T x n * 2^k := by
  induction n generalizing x with
  | zero =>
    by_cases hx : T x = true
    · have hc : count T x 0 = 1 := by simp [count, hx]
      simpa only [Nat.zero_add, hc, Nat.one_mul, Nat.mul_one] using
        eventual_drop ht hp (bad x)
    · exact ⟨0, fun k _ => by simp [count_off ht hx]⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih (x ++ [false])
    obtain ⟨r, hr⟩ := ih (x ++ [true])
    refine ⟨max l r, fun k hk => ?_⟩
    have h := Nat.add_le_add (hl k (Nat.le_trans (Nat.le_max_left _ _) hk))
      (hr k (Nat.le_trans (Nat.le_max_right _ _) hk))
    rw [Nat.succ_add, count, count.eq_2 T x n]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- For every positive binary tree and rational `0 < p/q < 1`, some cylinder retains
at least a fraction `1 − p/q` of its extensions at every further level. -/
theorem individual {T : Test} (ht : IsTree T) (hpos : Positive T)
    {p q : Nat} (hp : 0 < p) (_hpq : p < q) : ∃ x, Good T p q x := by
  obtain ⟨a, ha⟩ := hpos
  apply Classical.byContradiction
  intro h
  have bad : ∀ x, ¬Good T p q x := fun x hx => h ⟨x, hx⟩
  have iterate (j : Nat) : ∃ n : Nat,
      a * (q * count T [] n) + j * 2^n ≤ a * (q * 2^n) := by
    induction j with
    | zero =>
      have h₀ := Nat.mul_le_mul_left a (Nat.mul_le_mul_left q (count_le T [] 0))
      exact ⟨0, by simpa using h₀⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := level_drop ht hp bad [] n
      have h₁ := Nat.mul_le_mul_left a (hk k (Nat.le_refl k))
      have h₂ := Nat.mul_le_mul_right (2^k) (ha n)
      have h₃ := Nat.mul_le_mul_right (2^k) hn
      refine ⟨n+k, ?_⟩
      rw [Nat.pow_add, Nat.succ_mul]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at h₁ h₂ h₃ ⊢
      omega
  obtain ⟨n, hn⟩ := iterate (a*q+1)
  rw [Nat.succ_mul, Nat.mul_assoc a q] at hn
  have := Nat.two_pow_pos n
  omega

end Positive_Trees.Density
