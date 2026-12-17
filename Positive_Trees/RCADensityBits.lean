module

public import Positive_Trees.RCADensityCounts
import all Positive_Trees.RCAPadding

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

section
variable {M : Type} [Arithmetic M]

/-- Position j from the left, excluding the sentinel one. -/
def OneBit (x j : M) : Prop :=
  x / E (ht x - (j+1)) ≠ 2 * ((x / E (ht x - (j+1))) / 2)

def EvenOnes (x : M) : Prop :=
  0 < x ∧ ∀ j < ht x, 2*j < ht x → OneBit x (2*j)

/-- The visible part of the block [s,b) is all zero. -/
def Blank (s b x : M) : Prop :=
  ∀ j < ht x, s ≤ j → j < b → ¬ OneBit x j

end

variable {M : Type} [Model M] {x y j d n s b : M}

theorem bit_before (hx : 0 < x) (hd : d ≤ 1) (hj : j < ht x) :
    OneBit (2*x+d) j ↔ OneBit x j := by
  unfold OneBit
  rw [Padding.child_ht hx hd]
  rw [show ht x + 1 - (j+1) = ht x - (j+1) + 1 by
        rw [tsub_add_eq_add_tsub (succ_le.mpr hj)], Padding.div_shift x _ hd]

theorem bit_last (hx : 0 < x) (hd : d ≤ 1) :
    OneBit (2*x+d) (ht x) ↔ d ≠ 0 := by
  have one (v : M) : v / 1 = v := by
    apply le_antisymm
    · rw [div_le_iff_lt_mul zero_lt_one, mul_one]
      exact lt_succ.mpr le_rfl
    rw [le_div_iff_mul_le zero_lt_one, mul_one]
  unfold OneBit
  rw [Padding.child_ht hx hd, tsub_self, E_zero, one, Padding.div_bit _ hd]
  simp

theorem even_child (hx : 0 < x) (hd : d ≤ 1) :
    EvenOnes (2*x+d) ↔ EvenOnes x ∧ (∀ j, ht x = 2*j → d ≠ 0) := by
  have step := Padding.child_ht hx hd
  have dbl (j : M) : j ≤ 2*j := by rw [two_mul]; exact le_self_add
  constructor
  · intro h
    refine ⟨⟨hx,?_⟩,?_⟩
    · intro i _ hi
      refine (bit_before hx hd hi).mp (h.2 _ ?_ ?_)
      · rw [step]; exact lt_succ.mpr ((dbl i).trans hi.le)
      rw [step]; exact lt_succ.mpr hi.le
    intro i eq
    apply (bit_last hx hd).mp
    rw [eq]
    apply h.2
    · rw [step,eq]; exact lt_succ.mpr (dbl i)
    rw [step,eq]; exact lt_succ.mpr le_rfl
  rintro ⟨h,ok⟩
  refine ⟨Padding.child_pos hx _, ?_⟩
  intro i _ lt
  rw [step] at lt
  rcases (lt_succ.mp lt).eq_or_lt with eq|lt
  · rw [eq]
    exact (bit_last hx hd).mpr (ok i eq.symm)
  exact (bit_before hx hd lt).mpr (h.2 i ((dbl i).trans_lt lt) lt)

theorem even_coded : D (EvenOnes (M := M)) := by
  unfold EvenOnes OneBit
  internal

theorem even_perfect : Perfect (EvenOnes (M := M)) := by
  have right (x : M) (h : EvenOnes x) : EvenOnes (2*x+1) :=
    (even_child h.1 le_rfl).mpr ⟨h,fun _ _ => one_ne_zero⟩
  have left (x : M) (h : EvenOnes x) (odd : ∀ j, ht x ≠ 2*j) : EvenOnes (2*x) := by
    simpa using (even_child h.1 zero_le_one).mpr ⟨h,fun j e => (odd j e).elim⟩
  refine ⟨⟨fun _ h => h.1, ?_⟩, by simp [EvenOnes], fun x h => .inr (right x h), ?_⟩
  · intro x hc hx
    rcases hc with h|h
    · exact ((even_child hx zero_le_one).mp (by simpa using h)).1
    exact ((even_child hx le_rfl).mp h).1
  intro x h
  by_cases odd : ∀ j, ht x ≠ 2*j
  · exact ⟨x, ⟨0,zero_le,by simp,by simp⟩, left x h odd, right x h⟩
  push Not at odd
  obtain ⟨i,hi⟩ := odd
  refine ⟨2*x+1, ⟨1,le_add_self,by rw [E_one,mul_comm]; exact le_self_add,?_⟩,
    left _ (right _ h) ?_, right _ (right _ h)⟩
  · rw [E_one,mul_comm (x+1),mul_add,mul_one]
    exact add_lt_add_right one_lt_two _
  intro j e
  rw [ht_right h.1,hi] at e
  have h₁ := Padding.div_bit i (le_refl (1 : M))
  rw [e] at h₁
  have h₂ := Padding.div_bit j (zero_le_one (α := M))
  rw [add_zero] at h₂
  rw [h₂] at h₁
  rw [h₁] at e
  exact (lt_succ.mpr le_rfl).ne e.symm

theorem blank_before (le : ht x ≤ s) : Blank s b x :=
  fun _ lt ge => ((lt.trans_le le).not_ge ge).elim

theorem blank_child (hx : 0 < x) (hd : d ≤ 1) :
    Blank s b (2*x+d) ↔ Blank s b x ∧ (s ≤ ht x → ht x < b → d = 0) := by
  have step := Padding.child_ht hx hd
  constructor
  · intro h
    constructor
    · intro j lt ge hb one
      exact h j (by rw [step]; exact lt_succ.mpr lt.le) ge hb ((bit_before hx hd lt).mpr one)
    intro ge lt
    exact not_not.mp (fun ne => h _ (by rw [step]; exact lt_succ.mpr le_rfl)
      ge lt ((bit_last hx hd).mpr ne))
  rintro ⟨h,ok⟩ j lt ge hb one
  rw [step] at lt
  rcases (lt_succ.mp lt).eq_or_lt with rfl|lt
  · exact (bit_last hx hd).mp one (ok ge hb)
  exact h _ lt ge hb ((bit_before hx hd lt).mp one)

end Positive_Trees.RCA.Density
