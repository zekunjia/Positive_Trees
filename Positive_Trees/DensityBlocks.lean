module

public import Positive_Trees.DensityCore

@[expose] public section

namespace Positive_Trees.Density

theorem count_cover (P Q R : Test) (x : Word) (n : Nat)
    (h : ∀ w : Word, w.length = x.length + n →
      P w = true → Q w = true ∨ R w = true) :
    count P x n ≤ count Q x n + count R x n := by
  induction n generalizing x with
  | zero =>
    specialize h x rfl
    simp only [count]
    split <;> split <;> split <;> simp_all
  | succ n ih =>
    have step (b : Bool) := ih (x ++ [b]) (by
      intro w hw
      simp only [List.length_append, List.length_cons, List.length_nil] at hw
      exact h w (by omega))
    rw [count, count.eq_2 Q x n, count.eq_2 R x n]
    have := step true
    have := step false
    omega

theorem count_neg (P : Test) (x : Word) (n : Nat) :
    count P x n + count (fun w => !P w) x n = 2^n := by
  induction n generalizing x with
  | zero => cases h : P x <;> simp [count, h]
  | succ n ih =>
    rw [count, count.eq_2 _ x n, Nat.pow_succ]
    have := ih (x ++ [true])
    have := ih (x ++ [false])
    omega

theorem count_const (b : Bool) (x : Word) (n : Nat) :
    count (fun _ => b) x n = if b then 2^n else 0 := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih => cases b <;> simp [count, ih, Nat.pow_succ, Nat.mul_two]

private theorem count_shift (P Q : Test) (x y : Word) (n : Nat)
    (h : ∀ w : Word, P (x ++ w) = Q (y ++ w)) :
    count P x n = count Q y n := by
  induction n generalizing x y with
  | zero =>
    have hx : P x = Q y := by simpa using h []
    simp [count, hx]
  | succ n ih =>
    have step (b : Bool) := ih (x ++ [b]) (y ++ [b]) (by
      intro w
      simp only [List.append_assoc]
      exact h _)
    rw [count, count.eq_2 Q y n, step false, step true]

def zeros (t b : Nat) (x : Word) : Bool :=
  decide ((x.drop t).take b = List.replicate b false)

theorem zeros_long {x : Word} {t b : Nat} (h : zeros t b x = true) (hb : 0 < b) :
    t + b ≤ x.length := by
  have hlen := congrArg List.length (of_decide_eq_true h)
  simp only [List.length_take, List.length_drop, List.length_replicate] at hlen
  omega

theorem zeros_extend {x : Word} {t b : Nat} (h : zeros t b x = true)
    (hl : t + b ≤ x.length) (y : Word) : zeros t b (x ++ y) = true := by
  unfold zeros
  rw [List.drop_append_of_le_length (show t ≤ x.length by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact h

private theorem count_initial (b r : Nat) : count (zeros 0 b) [] (b+r) = 2^r := by
  induction b with
  | zero =>
    have h : zeros 0 0 = fun _ => true := by funext w; simp [zeros]
    simp [h, count_const]
  | succ b ih =>
    rw [Nat.succ_add, count]
    have h₀ := count_shift (zeros 0 (b+1)) (zeros 0 b) [false] [] (b+r)
      (by intro w; simp [zeros, List.replicate_succ])
    have h₁ := count_shift (zeros 0 (b+1)) (fun _ => false) [true] [] (b+r)
      (by intro w; simp [zeros, List.replicate_succ])
    rw [List.nil_append, List.nil_append, h₀, h₁, ih, count_const]
    simp

theorem count_zeros (x : Word) (s b r : Nat) :
    2^b * count (zeros (x.length + s) b) x (s + (b+r)) = 2^(s + (b+r)) := by
  induction s generalizing x with
  | zero =>
    have h := count_shift (zeros x.length b) (zeros 0 b) x [] (b+r)
      (by intro w; simp [zeros])
    simp [h, count_initial, Nat.pow_add]
  | succ s ih =>
    have step (bit : Bool) := ih (x ++ [bit])
    simp only [List.length_append, List.length_cons, List.length_nil,
      Nat.add_right_comm x.length 1 s, Nat.add_assoc] at step
    rw [Nat.succ_add, count, Nat.mul_add, Nat.pow_succ, Nat.mul_two]
    simp only [step]

end Positive_Trees.Density
