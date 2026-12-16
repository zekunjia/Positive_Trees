module

public import Positive_Trees.RCANumbers

@[expose] public section

namespace Positive_Trees.RCA

section
variable {M : Type} [Arithmetic M]

theorem succ_le {x y : M} : x+1 ≤ y ↔ x < y :=
  Order.add_one_le_iff_of_not_isMax (fun h => (lt_add_of_pos_right x zero_lt_one).not_ge
    (h (le_of_lt (lt_add_of_pos_right x zero_lt_one))))

theorem lt_succ {x y : M} : x < y + 1 ↔ x ≤ y := by
  rw [← not_le, succ_le, not_lt]

theorem div_le_iff_lt_mul {a b c : M} (hb : 0 < b) : a/b ≤ c ↔ a < (c+1)*b := by
  rw [← not_lt, ← succ_le, le_div_iff_mul_le hb, not_le]

end

variable {M : Type} [Model M]

theorem c_all_le {f : M → M} {P : M → M → Prop} (hf : F f)
    (hp : D (fun z => P (p₁ z) (p₂ z))) : D (fun x => ∀ y ≤ f x, P x y) := by
  simpa only [lt_succ] using
    Model.c_all (P := P) (Model.c_add hf (Model.c_const 1)) hp

theorem c_ex_le {f : M → M} {P : M → M → Prop} (hf : F f)
    (hp : D (fun z => P (p₁ z) (p₂ z))) : D (fun x => ∃ y ≤ f x, P x y) := by
  simpa only [lt_succ] using
    Model.c_ex (P := P) (Model.c_add hf (Model.c_const 1)) hp

theorem c_ne {f g : M → M} (hf : F f) (hg : F g) : D (fun z => f z ≠ g z) :=
  Model.c_not (Model.c_eq hf hg)

theorem c_comp₂ {f : M → M → M} {u v : M → M}
    (hf : F (fun z => f (p₁ z) (p₂ z))) (hu : F u) (hv : F v) :
    F (fun z => f (u z) (v z)) := by
  simpa only [p₁_pair,p₂_pair] using Model.c_comp hf (Model.c_pair hu hv)

scoped macro "internal" : tactic => `(tactic|
  solve
    | repeat' first
      | assumption
      | exact Model.c_id
      | apply Model.c_const
      | apply Model.c_prop
      | apply Model.c_all
      | apply Model.c_ex
      | apply c_all_le
      | apply c_ex_le
      | apply c_ne
      | apply Model.c_add
      | apply Model.c_mul
      | apply Model.c_sub
      | apply Model.c_div
      | apply Model.c_min
      | apply Model.c_max
      | apply Model.c_E
      | apply Model.c_ht
      | apply Model.c_ceil
      | apply Model.c_get
      | apply Model.c_put
      | apply Model.c_pair
      | apply Model.c_fst
      | apply Model.c_snd
      | apply Model.c_lt
      | apply Model.c_le
      | apply Model.c_eq
      | apply Model.c_and
      | apply Model.c_or
      | apply Model.c_imp
      | apply Model.c_iff
      | apply Model.c_not
      | apply Model.c_ite
      | (apply Model.c_mem; assumption)
      | (apply Model.c_comp; assumption)
      | (apply c_comp₂; assumption))

end Positive_Trees.RCA
