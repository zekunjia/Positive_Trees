module

public import Positive_Trees.RCAClosure
public import Positive_Trees.RCARecursion

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- All operations used in the tree constructions preserve the given set part.
Functions are admitted exactly when their graphs are in S. -/
@[instance_reducible] def ModelsRCA0.model (r : ModelsRCA0 S) : Model M where
  toArithmetic := inferInstance
  F := Graph S
  D := fun P => {x | P x} ∈ S
  ind hp := r.induct (Matrix.param hp (Term.t_fst Term.var))
  recF := fun {f g} hf hg => r.recursion (f := f) (g := g) hf hg
  leastF := fun {P} hp he => r.least (P := P) hp he
  c_id := by apply r.bounded; arith_matrix
  c_const := by intro a; apply r.bounded; arith_matrix
  c_comp := by
    intro f g hf hg
    exact r.substitute (fun z => g (p₁ z)) (fun z v => f v = p₂ z)
      (by arith_matrix) (by arith_matrix)
  c_mem := by
    intro P f hp hf
    exact r.substitute f (fun _ v => P v) (by arith_matrix) (by arith_matrix)
  c_ite := by
    intro P _ f g hp hf hg
    unfold Graph
    simp_rw [ite_eq_iff]
    apply r.bounded
    arith_matrix
  c_prop := by
    intro p
    by_cases h : p
    · simpa only [h,eq_self] using
        r.bounded (P := fun _ => (0 : M) = 0) (by arith_matrix)
    · simpa only [h,not_true_eq_false,eq_self] using
        r.bounded (P := fun _ => ¬ (0 : M) = 0) (by arith_matrix)
  c_all := by
    intro f P hf hp
    exact r.substitute f (fun x v => ∀ y < v, P x y) (by arith_matrix) (by arith_matrix)
  c_ex := by
    intro f P hf hp
    exact r.substitute f (fun x v => ∃ y < v, P x y) (by arith_matrix) (by arith_matrix)
  c_add := fun hf hg => r.binary hf hg (fun f g => f + g) (by arith_matrix)
  c_mul := fun hf hg => r.binary hf hg (fun f g => f * g) (by arith_matrix)
  c_sub := fun hf hg => r.binary hf hg (fun f g => f - g) (by arith_matrix)
  c_div := fun hf hg => r.binary hf hg (fun f g => f / g) (by arith_matrix)
  c_min := fun hf hg => r.binary hf hg (fun f g => min (f) (g)) (by arith_matrix)
  c_max := fun hf hg => r.binary hf hg (fun f g => max (f) (g)) (by arith_matrix)
  c_E := fun hf => r.unary hf (fun f => E (f)) (by arith_matrix)
  c_ht := fun hf => r.unary hf (fun f => ht (f)) (by arith_matrix)
  c_ceil := fun hf hg hh => r.ternary hf hg hh (fun f g h => ceil (f) (g) (h)) (by arith_matrix)
  c_get := fun hf hg => r.binary hf hg (fun f g => get (f) (g)) (by arith_matrix)
  c_put := fun hf hg hh => r.ternary hf hg hh (fun f g h => put (f) (g) (h)) (by arith_matrix)
  c_pair := fun hf hg => r.binary hf hg (fun f g => pair (f) (g)) (by arith_matrix)
  c_fst := fun hf => r.unary hf (fun f => p₁ (f)) (by arith_matrix)
  c_snd := fun hf => r.unary hf (fun f => p₂ (f)) (by arith_matrix)
  c_lt := fun hf hg => r.compare hf hg (fun f g => f < g) (by arith_matrix)
  c_le := fun hf hg => r.compare hf hg (fun f g => f ≤ g) (by arith_matrix)
  c_eq := fun hf hg => r.compare hf hg (fun f g => f = g) (by arith_matrix)
  c_and := by intros; apply r.bounded; arith_matrix
  c_or := by intros; apply r.bounded; arith_matrix
  c_imp := by intros; apply r.bounded; arith_matrix
  c_iff := by intros; apply r.bounded; arith_matrix
  c_not := by intros; apply r.bounded; arith_matrix

end Positive_Trees.RCA
