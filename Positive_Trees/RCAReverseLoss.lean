module

public import Positive_Trees.RCAReverseUpper
import all Positive_Trees.RCAReverseUpper
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

variable {H c : M}

theorem Lab.coded (lab : Lab a b k P u) : D (Tr u) := by
  have du := lab.code
  unfold Tr
  internal

theorem Lab.width (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (ct : Counts (Tr u) H c) (hk : k ≤ ceil a b H) :
    get c 1 ≤ E (ceil a b H - k) + (ceil a b H + 1) ∧
    (k ≠ 0 → get c 1 = E (ceil a b H - k) + ((ceil a b H - k)+1)) := by
  have before : Before a b k 0 := by
    unfold Before
    rw [weight_zero hab]
    exact (eq_or_lt_of_le zero_le).imp Eq.symm id
  have h := (at_one.use (upper lab hab ct hk 0 zero_le)).2.2.2.1 lab.root before
  refine ⟨?_,h.2⟩
  by_cases eq : k = 0
  · simpa [W,weight_zero hab,eq] using h.1 eq
  rw [h.2 eq]
  exact add_le_add le_rfl (add_le_add_left tsub_le_self _)

/-- For the fixed half-measure instance the input is pruned and has
exactly 2^(n−1)+n nodes at each positive level n. -/
theorem Lab.half_width (lab : Lab 1 1 1 P u) (n : M) :
    ∃ c, Counts (Tr u) (n+1) c ∧ get c 1 = E n + (n+1) := by
  obtain ⟨c,ct⟩ := counts lab.coded lab.tree (n+1)
  have hab : (1:M) ≤ 1 ∧ (1:M) ≤ 1 := ⟨le_rfl,le_rfl⟩
  have eq : ceil 1 1 (n+1) = n+1 := by
    apply le_antisymm (weight_le hab _)
    simpa using weight_grow hab (n+1)
  have hk : 1 ≤ ceil 1 1 (n+1) := by rw [eq]; exact le_add_self
  refine ⟨c,ct,?_⟩
  simpa only [eq,add_tsub_cancel_right] using (lab.width hab ct hk).2 one_ne_zero

private theorem dominate {g j : M} (h : j + (j+4) ≤ g) : g+1 < E (g-j) := by
  obtain ⟨m,hm⟩ := exists_add_of_le h
  have eq : g = j + ((j+3+m)+1) := by rw [hm]; ring
  rw [eq, add_tsub_cancel_left, E_succ]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (lt_E _) zero_lt_two)
  exact le_trans (le_self_add (b := m+1)) (le_of_eq (by ring))

theorem Lab.live (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    {R : M → Prop} (dr : D R) (sub : ∀ x, R x → Tr u x) (pr : Perfect R)
    (br : Bound R a b k) (x) (hx : 0 < x) (eq : u x = full) : R x := by
  by_contra miss
  let H := b*(ht x + (ht x+4) + k)
  have grow : ht x + (ht x+4) + k ≤ ceil a b H := weight_grow hab _
  have hk : k ≤ ceil a b H := le_add_self.trans grow
  have hheight : ht x + (ht x+4) ≤ ceil a b H := le_self_add.trans grow
  have hn : ht x ≤ H := (le_self_add.trans hheight).trans (weight_le hab H)
  have big : ceil a b H + 1 < W a b (ceil a b H) (ht x) := by
    have he := weight_le hab (ht x)
    exact dominate ((add_le_add he (add_le_add_left he _)).trans hheight)
  obtain ⟨c,ct⟩ := counts lab.coded lab.tree H
  obtain ⟨d,cr⟩ := counts dr pr.1 H
  have root := (lab.width hab ct hk).1
  have low := cr.minimum pr.1 br hab hk
  have loss := ct.loss cr sub hx hn miss
  have high := upper lab hab ct hk (ht x) hn
  rw [(high x ((ht_iff hx).mp rfl).2 ⟨hx,rfl⟩).1 eq,add_comm] at loss
  exact (add_lt_add_of_le_of_lt low big).not_ge (loss.trans root)

end Positive_Trees.RCA.Reverse
