module

public import Positive_Trees.RCAReverseMachine
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

def Tr (u : M → M) (x : M) : Prop := 0 < x ∧ u x ≠ dead

theorem Lab.tree (lab : Lab a b k P u) : Tree (Tr u) := by
  refine ⟨fun _ h => h.1,fun x h hx => ⟨hx, ?_⟩⟩
  intro eq
  rcases h with h|h
  · apply h.2
    rw [lab.l x hx, eq]
    norm_num [left, start, dead, pair_inj]
  · apply h.2
    rw [lab.r x hx, eq]
    norm_num [right, start, dead, pair_inj]

theorem Lab.pruned (lab : Lab a b k P u) : Pruned (Tr u) := by
  intro x hx
  refine Or.inl ⟨left_pos hx.1,?_⟩
  rw [lab.l x hx.1]
  have ne := hx.2
  unfold left
  split_ifs <;> first | exact ne | norm_num [spine, lo, hi, start, dead, pair_inj]

theorem Lab.idle (lab : Lab a b k P u) {x : M} (hx : 0 < x)
    (hs : u x ≠ start) (flat : ceil a b (ht x+1) = ceil a b (ht x)) :
    u (2*x) = u x ∧ u (2*x+1) = dead := by
  rw [lab.l x hx, lab.r x hx]
  simp [left, right, hs, flat]

theorem Lab.first (lab : Lab a b k P u) {x : M} (hx : 0 < x)
    (hs : u x = start) (h : ready a b k (ht x)) :
    u (2*x) = spine 1 ∧ u (2*x+1) = fork 0 := by
  rw [lab.l x hx, lab.r x hx, hs]
  simp [left, right, h]

theorem Lab.wait (lab : Lab a b k P u) {x : M} (hx : 0 < x)
    (hs : u x = start) (h : ¬ ready a b k (ht x)) :
    u (2*x) = start ∧ u (2*x+1) = (if k = 0 then full else dead) := by
  rw [lab.l x hx, lab.r x hx, hs]
  simp [left, right, h]

theorem Lab.full_step (lab : Lab a b k P u) {x : M} (hx : 0 < x)
    (hs : u x = full) (inc : ceil a b (ht x+1) ≠ ceil a b (ht x)) :
    u (2*x) = full ∧ u (2*x+1) = full := by
  rw [lab.l x hx, lab.r x hx, hs]
  norm_num [left, right, full, start, pair_inj, inc]

theorem Lab.spine_step (lab : Lab a b k P u) {x i : M} (hx : 0 < x)
    (hs : u x = spine i) (inc : ceil a b (ht x+1) ≠ ceil a b (ht x)) :
    u (2*x) = spine (i+1) ∧ u (2*x+1) = fork i := by
  rw [lab.l x hx, lab.r x hx, hs]
  norm_num [left, right, spine, fork, start, pair_inj, inc]

theorem Lab.fork_step (lab : Lab a b k P u) {x i : M} (hx : 0 < x)
    (hs : u x = fork i) (inc : ceil a b (ht x+1) ≠ ceil a b (ht x)) :
    u (2*x) = lo i 0 ∧ u (2*x+1) = hi i 0 := by
  rw [lab.l x hx, lab.r x hx, hs]
  norm_num [left, right, fork, lo, hi, start, pair_inj, inc]

theorem Lab.lo_step (lab : Lab a b k P u) {x i t : M} (hx : 0 < x)
    (hs : u x = lo i t) (inc : ceil a b (ht x+1) ≠ ceil a b (ht x)) :
    u (2*x) = lo i (t+1) ∧ u (2*x+1) = (if seen P i t then dead else full) := by
  rw [lab.l x hx, lab.r x hx, hs]
  norm_num [left, right, lo, dead, start, pair_inj, inc]

theorem Lab.hi_step (lab : Lab a b k P u) {x i t : M} (hx : 0 < x)
    (hs : u x = hi i t) (inc : ceil a b (ht x+1) ≠ ceil a b (ht x)) :
    u (2*x) = hi i (t+1) ∧ u (2*x+1) = (if seen P i t then full else dead) := by
  rw [lab.l x hx, lab.r x hx, hs]
  norm_num [left, right, hi, dead, start, pair_inj, inc]

end Positive_Trees.RCA.Reverse
