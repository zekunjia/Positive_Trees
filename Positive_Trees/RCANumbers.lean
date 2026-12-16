module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Positive_Trees.RCA

class Arithmetic (M : Type) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M, SuccAddOrder M, Sub M, OrderedSub M, Div M where
  E : M → M
  ht : M → M
  ceil : M → M → M → M
  pair : M → M → M
  p₁ : M → M
  p₂ : M → M
  get : M → M → M
  put : M → M → M → M
  E_zero : E 0 = 1
  E_succ (x : M) : E (x+1) = 2*E x
  E_add (x y : M) : E (x+y) = E x * E y
  E_mono : StrictMono E
  lt_E (x : M) : x < E x
  ht_iff {x n : M} (hx : 0<x) : ht x = n ↔ E n ≤ x ∧ x < E (n+1)
  le_div_iff_mul_le {a b c : M} (hb : 0 < b) : c ≤ a/b ↔ c*b ≤ a
  ceil_le {a b n j : M} (hb : 0 < b) : ceil a b n ≤ j ↔ a*n ≤ b*j
  p₁_pair (x y : M) : p₁ (pair x y) = x
  p₂_pair (x y : M) : p₂ (pair x y) = y
  pair_p (x : M) : pair (p₁ x) (p₂ x) = x
  get_put (c i v : M) : get (put c i v) i = v
  get_put_ne (c i v : M) {j : M} (h : j ≠ i) : get (put c i v) j = get c j

export Arithmetic (E ht ceil pair p₁ p₂ get put get_put get_put_ne p₁_pair p₂_pair pair_p
  E_zero E_succ E_add E_mono lt_E ht_iff le_div_iff_mul_le ceil_le)

class Model (M : Type) extends Arithmetic M where
  F : (M → M) → Prop
  D : (M → Prop) → Prop
  ind {P : M → Prop} (hp : D P) (hz : P 0) (hs : ∀ i, P i → P (i+1)) (n : M) : P n
  recF {f : M → M} {g : M → M → M → M} (hf : F f)
      (hg : F (fun z => g (p₁ z) (p₁ (p₂ z)) (p₂ (p₂ z)))) :
    ∃ u : M → M → M, F (fun z => u (p₁ z) (p₂ z)) ∧
      (∀ i, u i 0 = f i) ∧ ∀ i n, u i (n+1) = g i n (u i n)
  leastF {P : M → M → Prop} (hp : D (fun z => P (p₁ z) (p₂ z))) (he : ∀ i, ∃ j, P i j) :
    ∃ f : M → M, F f ∧ (∀ i, P i (f i)) ∧ ∀ i j, P i j → f i ≤ j
  c_id : F (fun x => x)
  c_const (a : M) : F (fun _ => a)
  c_comp {f g : M → M} : F f → F g → F (fun x => f (g x))
  c_mem {P : M → Prop} {f : M → M} : D P → F f → D (fun x => P (f x))
  c_ite {P : M → Prop} [DecidablePred P] {f g : M → M} :
    D P → F f → F g → F (fun x => if P x then f x else g x)
  c_prop (p : Prop) : D (fun _ => p)
  c_all {f : M → M} {P : M → M → Prop} : F f → D (fun z => P (p₁ z) (p₂ z)) →
    D (fun x => ∀ y < f x, P x y)
  c_ex {f : M → M} {P : M → M → Prop} : F f → D (fun z => P (p₁ z) (p₂ z)) →
    D (fun x => ∃ y < f x, P x y)
  c_add {f g : M → M} : F f → F g → F (fun x => f x + g x)
  c_mul {f g : M → M} : F f → F g → F (fun x => f x * g x)
  c_sub {f g : M → M} : F f → F g → F (fun x => f x - g x)
  c_div {f g : M → M} : F f → F g → F (fun x => f x / g x)
  c_min {f g : M → M} : F f → F g → F (fun x => min (f x) (g x))
  c_max {f g : M → M} : F f → F g → F (fun x => max (f x) (g x))
  c_E {f : M → M} : F f → F (fun x => E (f x))
  c_ht {f : M → M} : F f → F (fun x => ht (f x))
  c_ceil {f g h : M → M} : F f → F g → F h → F (fun x => ceil (f x) (g x) (h x))
  c_get {f g : M → M} : F f → F g → F (fun x => get (f x) (g x))
  c_put {f g h : M → M} : F f → F g → F h → F (fun x => put (f x) (g x) (h x))
  c_pair {f g : M → M} : F f → F g → F (fun x => pair (f x) (g x))
  c_fst {f : M → M} : F f → F (fun x => p₁ (f x))
  c_snd {f : M → M} : F f → F (fun x => p₂ (f x))
  c_lt {f g : M → M} : F f → F g → D (fun x => f x < g x)
  c_le {f g : M → M} : F f → F g → D (fun x => f x ≤ g x)
  c_eq {f g : M → M} : F f → F g → D (fun x => f x = g x)
  c_and {f g : M → Prop} : D f → D g → D (fun x => f x ∧ g x)
  c_or {f g : M → Prop} : D f → D g → D (fun x => f x ∨ g x)
  c_imp {f g : M → Prop} : D f → D g → D (fun x => f x → g x)
  c_iff {f g : M → Prop} : D f → D g → D (fun x => f x ↔ g x)
  c_not {f : M → Prop} : D f → D (fun x => ¬ f x)

export Model (F D ind recF leastF)

variable {M : Type} [Model M]
end Positive_Trees.RCA
