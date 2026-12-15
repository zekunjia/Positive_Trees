module

public import Positive_Trees.DensityPerfect

@[expose] public section

namespace Positive_Trees.Density

def Accurate (T : Test) (i : Nat) (x : Word) : Prop :=
  Good T 1 (2^(i+3)) x

def Choices (T : Test) (f : Nat → Word) : Prop := ∀ i, Accurate T i (f i)

def Lists (T : Test) (C : Nat → List Word) : Prop :=
  ∀ i, ∃ x ∈ C i, Accurate T i x

theorem singleton {T : Test} {f : Nat → Word} (h : Choices T f) :
    Lists T (fun i => [f i]) :=
  fun i => ⟨f i, by simp, h i⟩

theorem late_loss {H : Stages} {e : Nat} (x : Word) (s : Nat)
    (hf : First H e (x.length + s)) :
    2^(e+3) * count (codingTree H) x (s+(e+3)) + 2^(s+(e+3)) ≤
      2^(e+3) * 2^(s+(e+3)) := by
  let P := zeros (x.length + s) (e+3)
  let m := s+(e+3)
  have h := count_cover P (fun w => !codingTree H w) (fun _ => false) x m (by
    intro w _ hw
    left
    have h' : codingTree H w ≠ true := fun hmem =>
      (codingTree_iff.mp hmem) e (blocked_iff.mpr ⟨_, hf, hw⟩)
    simp [h'])
  simp only [count_const, Bool.false_eq_true, ite_false, Nat.add_zero] at h
  have h' := Nat.add_le_add_left h (count (codingTree H) x m)
  rw [count_neg] at h'
  have h'' := Nat.mul_le_mul_left (2^(e+3)) h'
  rw [Nat.mul_add] at h''
  have hz : 2^(e+3) * count P x m = 2^m := count_zeros x s (e+3) 0
  rw [hz] at h''
  exact h''

theorem accurate_bounds_first {H : Stages} {e t : Nat} {x : Word}
    (hf : First H e t) (hx : Accurate (codingTree H) (e+1) x) :
    t < x.length := by
  apply Nat.lt_of_not_ge
  intro hl
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h := late_loss x s hf
  have hg := hx (s+(e+3))
  rw [show e+1+3 = (e+3)+1 by omega, Nat.pow_succ, Nat.mul_right_comm (2^(e+3)) 2,
    Nat.mul_right_comm (2^(e+3)) 2, Nat.one_mul] at hg
  have := Nat.two_pow_pos (s+(e+3))
  omega

def maxLength : List Word → Nat
  | [] => 0
  | x::xs => max x.length (maxLength xs)

theorem le_maxLength {x : Word} {xs : List Word} (hx : x ∈ xs) :
    x.length ≤ maxLength xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [maxLength]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem lists_bound {H : Stages} {C : Nat → List Word} (hC : Lists (codingTree H) C)
    {e t : Nat} (hf : First H e t) : t < maxLength (C (e+1)) := by
  obtain ⟨x, hx, hg⟩ := hC (e+1)
  exact Nat.lt_of_lt_of_le (accurate_bounds_first hf hg) (le_maxLength hx)

def Decides (H : Stages) (D : Nat → Bool) : Prop :=
  ∀ e, D e = true ↔ ∃ t, H e t = true

def decode (H : Stages) (C : Nat → List Word) (e : Nat) : Bool :=
  (List.range (maxLength (C (e+1)))).any (H e)

theorem decode_correct {H : Stages} {C : Nat → List Word} (hC : Lists (codingTree H) C) :
    Decides H (decode H C) := by
  intro e
  rw [decode, List.any_eq_true]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := exists_first ht
    exact ⟨s, List.mem_range.mpr (lists_bound hC hs), hs.1⟩

theorem diagonal (simulate : (Nat → Bool) → Nat → Nat → Nat → Bool)
    (Z : Nat → Bool) (C : Nat → List Word)
    (hC : Lists (codingTree (fun e t => simulate Z e e t)) C) (e : Nat) :
    decode (fun j t => simulate Z j j t) C e = true ↔ ∃ t, simulate Z e e t = true :=
  decode_correct hC e

end Positive_Trees.Density
