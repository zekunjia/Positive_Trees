module

public import Positive_Trees.RCAReverseStates
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

variable {x n H : M}

def At (n x : M) := 0 < x ∧ ht x = n

theorem At.pos (hx : At n x) : 0 < x := hx.1
theorem At.eq (hx : At n x) : ht x = n := hx.2

theorem At.lt (hx : At n x) : x < E (n+1) := ((ht_iff hx.1).mp hx.2).2

theorem At.l (hx : At n x) : At (n+1) (2*x) :=
  ⟨left_pos hx.1, by rw [ht_left hx.1, hx.2]⟩

theorem At.r (hx : At n x) : At (n+1) (2*x+1) :=
  ⟨right_pos hx.1, by rw [ht_right hx.1, hx.2]⟩

theorem at_one : At (0 : M) 1 := ⟨zero_lt_one,ht_one⟩

def All (n : M) (p : M → Prop) := ∀ x < E (n+1), At n x → p x

theorem At.use {p : M → Prop} (hx : At n x) (h : All n p) : p x := h x hx.lt hx

def Rising (a b n : M) := ceil a b (n+1) = ceil a b n + 1

theorem At.rise (hx : At n x) (hr : Rising a b n) : ceil a b (ht x + 1) ≠ ceil a b (ht x) := by
  rw [hx.2, show ceil a b (n+1) = _ from hr]
  exact (lt_succ.mpr le_rfl).ne'

theorem At.idle (hx : At n x) (lab : Lab a b k P u)
    (flat : ceil a b (n+1) = ceil a b n) (hs : u x ≠ start) :
    u (2*x) = u x ∧ u (2*x+1) = dead :=
  lab.idle hx.1 hs (by rw [hx.2]; exact flat)

theorem back (Q : M → Prop) (dq : D Q) (step : ∀ n ≤ H, (n < H → Q (n+1)) → Q n) :
    ∀ n ≤ H, Q n := by
  have h : ∀ i, i ≤ H → Q (H-i) := by
    apply ind
    · internal
    · intro _
      rw [tsub_zero]
      exact step H le_rfl fun h => (lt_irrefl _ h).elim
    · intro i hi h
      apply step _ tsub_le_self
      intro _
      have e : H - (i+1) + 1 = H-i := by
        rw [tsub_add_eq_add_tsub h, add_tsub_add_eq_tsub_right]
      rw [e]
      exact hi (le_self_add.trans h)
  intro n hn
  simpa only [tsub_tsub_cancel_of_le hn] using h (H-n) tsub_le_self

def Before (a b k n : M) := k = 0 ∨ ceil a b n < k

def Goal (a b k G n : M) := if k = 0 then W a b G n else E (G-k)

theorem Before.bound {G : M} (h : Before a b k n) : Goal a b k G n ≤ W a b G n := by
  unfold Goal W
  split
  · exact le_rfl
  · exact E_mono.monotone (tsub_le_tsub_left (h.resolve_left ‹k ≠ 0›).le G)

theorem Before.first (h : Before a b k n) (hab : 1 ≤ a ∧ a ≤ b)
    (hr : ready a b k n) (G : M) : Goal a b k G n = W a b G (n+1) := by
  unfold Goal W
  rcases hr with ⟨z,flat⟩|⟨nz,hl⟩
  · rw [ite_eq_left z,flat]
  have lt := h.resolve_left nz
  have hh : ceil a b (n+1) = k := by
    rcases weight_step hab n with eq | eq
    · exact (lt.not_ge (hl.trans_eq eq)).elim
    exact le_antisymm (eq.trans_le (succ_le.mpr lt)) hl
  rw [ite_eq_right nz,hh]

theorem Before.wait (_h : Before a b k n) (hab : 1 ≤ a ∧ a ≤ b)
    (hr : ¬ ready a b k n) (G : M) :
    Before a b k (n+1) ∧
    Goal a b k G n = Goal a b k G (n+1) + (if k = 0 then W a b G (n+1) else 0)
      ∨ k = 0 ∧ G < ceil a b (n+1) := by
  by_cases hz : k = 0
  · rcases lt_or_ge G (ceil a b (n+1)) with lt|ge
    · exact Or.inr ⟨hz,lt⟩
    have inc := (weight_step hab n).resolve_left fun eq => hr (.inl ⟨hz,eq⟩)
    exact Or.inl ⟨.inl hz, by simp [Goal,hz,W_step inc ge]⟩
  have lt := lt_of_not_ge fun h' => hr (.inr ⟨hz,h'⟩)
  exact Or.inl ⟨.inr lt, by simp [Goal,hz]⟩

end Positive_Trees.RCA.Reverse
