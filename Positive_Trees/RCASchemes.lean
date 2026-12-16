module

public import Positive_Trees.RCANumbers

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M]

/-- Number terms in one free variable, with parameters. Tuples use pairing. -/
inductive Term : (M → M) → Prop where
  | var : Term (fun x => x)
  | const (a : M) : Term (fun _ => a)
  | t_add {f g : M → M} : Term f → Term g → Term (fun x => f x + g x)
  | t_mul {f g : M → M} : Term f → Term g → Term (fun x => f x * g x)
  | t_sub {f g : M → M} : Term f → Term g → Term (fun x => f x - g x)
  | t_div {f g : M → M} : Term f → Term g → Term (fun x => f x / g x)
  | t_min {f g : M → M} : Term f → Term g → Term (fun x => min (f x) (g x))
  | t_max {f g : M → M} : Term f → Term g → Term (fun x => max (f x) (g x))
  | t_E {f : M → M} : Term f → Term (fun x => E (f x))
  | t_ht {f : M → M} : Term f → Term (fun x => ht (f x))
  | t_ceil {f g h : M → M} : Term f → Term g → Term h → Term (fun x => ceil (f x) (g x) (h x))
  | t_get {f g : M → M} : Term f → Term g → Term (fun x => get (f x) (g x))
  | t_put {f g h : M → M} : Term f → Term g → Term h → Term (fun x => put (f x) (g x) (h x))
  | t_pair {f g : M → M} : Term f → Term g → Term (fun x => pair (f x) (g x))
  | t_fst {f : M → M} : Term f → Term (fun x => p₁ (f x))
  | t_snd {f : M → M} : Term f → Term (fun x => p₂ (f x))

/-- Bounded arithmetic predicates with number and set parameters, indexed by their
interpretations. In a quantifier the new variable is paired with the old one. -/
inductive Matrix (S : Set (Set M)) : (M → Prop) → Prop where
  | mem {A : Set M} {t : M → M} : A ∈ S → Term t → Matrix S (fun x => t x ∈ A)
  | eq {f g : M → M} : Term f → Term g → Matrix S (fun x => f x = g x)
  | lt {f g : M → M} : Term f → Term g → Matrix S (fun x => f x < g x)
  | le {f g : M → M} : Term f → Term g → Matrix S (fun x => f x ≤ g x)
  | and {P Q} : Matrix S P → Matrix S Q → Matrix S (fun x => P x ∧ Q x)
  | or {P Q} : Matrix S P → Matrix S Q → Matrix S (fun x => P x ∨ Q x)
  | imp {P Q} : Matrix S P → Matrix S Q → Matrix S (fun x => P x → Q x)
  | iff {P Q} : Matrix S P → Matrix S Q → Matrix S (fun x => P x ↔ Q x)
  | neg {P} : Matrix S P → Matrix S (fun x => ¬ P x)
  | all {t : M → M} {P : M → M → Prop} : Term t → Matrix S (fun z => P (p₁ z) (p₂ z)) →
      Matrix S (fun x => ∀ y < t x, P x y)
  | ex {t : M → M} {P : M → M → Prop} : Term t → Matrix S (fun z => P (p₁ z) (p₂ z)) →
      Matrix S (fun x => ∃ y < t x, P x y)


/-- One unbounded existential block over a bounded matrix. -/
def SigmaOne (S : Set (Set M)) (P : M → Prop) : Prop :=
  ∃ Q : M → M → Prop, Matrix S (fun z => Q (p₁ z) (p₂ z)) ∧ ∀ x, P x ↔ ∃ y, Q x y

/-- The two schemes of RCA₀ in the arithmetic language with finite coding functions. -/
structure ModelsRCA0 (S : Set (Set M)) : Prop where
  induction {P : M → Prop} : SigmaOne S P → P 0 → (∀ i, P i → P (i+1)) → ∀ i, P i
  comprehension {P : M → Prop} : SigmaOne S P → SigmaOne S (fun i => ¬ P i) →
    {x | P x} ∈ S

def Graph (S : Set (Set M)) (f : M → M) : Prop :=
  {z | f (p₁ z) = p₂ z} ∈ S

variable {S : Set (Set M)}

theorem Matrix.param {P : M → Prop} {t : M → M} (h : {x | P x} ∈ S) (ht : Term t) :
    Matrix S (fun z => P (t z)) := Matrix.mem h ht

theorem Matrix.app {f x y : M → M} (hf : Graph S f) (hx : Term x) (hy : Term y) :
    Matrix S (fun z => f (x z) = y z) := by
  simpa only [p₁_pair, p₂_pair] using
    Matrix.param (P := fun z => f (p₁ z) = p₂ z) hf (Term.t_pair hx hy)

theorem Matrix.rel {R : M → M → Prop} {x y : M → M}
    (h : {z | R (p₁ z) (p₂ z)} ∈ S) (hx : Term x) (hy : Term y) :
    Matrix S (fun z => R (x z) (y z)) := by
  simpa only [p₁_pair, p₂_pair] using
    Matrix.param (P := fun z => R (p₁ z) (p₂ z)) h (Term.t_pair hx hy)

theorem Matrix.step {g : M → M → M → M} {x y z v : M → M}
    (h : Graph S (fun p => g (p₁ p) (p₁ (p₂ p)) (p₂ (p₂ p))))
    (hx : Term x) (hy : Term y) (hz : Term z) (hv : Term v) :
    Matrix S (fun t => g (x t) (y t) (z t) = v t) := by
  simpa only [p₁_pair, p₂_pair] using
    Matrix.app h (Term.t_pair hx (Term.t_pair hy hz)) hv

scoped macro "arith_matrix" : tactic => `(tactic|
  solve
    | repeat' first
      | assumption
      | exact Term.var
      | apply Term.const
      | apply Term.t_add
      | apply Term.t_mul
      | apply Term.t_sub
      | apply Term.t_div
      | apply Term.t_min
      | apply Term.t_max
      | apply Term.t_E
      | apply Term.t_ht
      | apply Term.t_ceil
      | apply Term.t_get
      | apply Term.t_put
      | apply Term.t_pair
      | apply Term.t_fst
      | apply Term.t_snd
      | apply Matrix.all
      | apply Matrix.ex
      | apply Matrix.and
      | apply Matrix.or
      | apply Matrix.neg
      | apply Matrix.iff
      | apply Matrix.imp
      | apply Matrix.lt
      | apply Matrix.le
      | (apply Matrix.step; assumption)
      | (apply Matrix.app; assumption)
      | apply Matrix.eq
      | (apply Matrix.rel; assumption)
      | (apply Matrix.param; assumption))

end Positive_Trees.RCA
