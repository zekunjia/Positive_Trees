module

public import Positive_Trees.RCAPreservation

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M]

/-- Arithmetical formulas with number and set parameters. Pairing adds a number
variable at each quantifier; there is no quantification over sets. -/
inductive Arithmetical (S : Set (Set M)) : (M → Prop) → Prop where
  | mem {A : Set M} {t : M → M} : A ∈ S → Term t → Arithmetical S (fun x => t x ∈ A)
  | eq {f g : M → M} : Term f → Term g → Arithmetical S (fun x => f x = g x)
  | lt {f g : M → M} : Term f → Term g → Arithmetical S (fun x => f x < g x)
  | le {f g : M → M} : Term f → Term g → Arithmetical S (fun x => f x ≤ g x)
  | and {P Q} : Arithmetical S P → Arithmetical S Q → Arithmetical S (fun x => P x ∧ Q x)
  | or {P Q} : Arithmetical S P → Arithmetical S Q → Arithmetical S (fun x => P x ∨ Q x)
  | imp {P Q} : Arithmetical S P → Arithmetical S Q → Arithmetical S (fun x => P x → Q x)
  | iff {P Q} : Arithmetical S P → Arithmetical S Q → Arithmetical S (fun x => P x ↔ Q x)
  | neg {P} : Arithmetical S P → Arithmetical S (fun x => ¬ P x)
  | all {P : M → M → Prop} : Arithmetical S (fun z => P (p₁ z) (p₂ z)) →
      Arithmetical S (fun x => ∀ y, P x y)
  | ex {P : M → M → Prop} : Arithmetical S (fun z => P (p₁ z) (p₂ z)) →
      Arithmetical S (fun x => ∃ y, P x y)

structure ModelsACA0 (S : Set (Set M)) : Prop extends ModelsRCA0 S where
  arithmetical_comprehension {P : M → Prop} : Arithmetical S P → Coded S P

variable {S : Set (Set M)}

private theorem coded_term (r : ModelsRCA0 S) {t : M → M} (h : Term t) : Graph S t := by
  let _ : Model M := r.model
  change F t
  induction h <;> internal

/-- Over RCA₀, arithmetical comprehension is equivalent to closure under
projection of coded binary relations. -/
theorem aca_iff_projection (r : ModelsRCA0 S) : ModelsACA0 S ↔ Projection S := by
  constructor
  · intro h P hp
    exact h.arithmetical_comprehension (.ex (P := P) (.mem hp .var))
  intro proj
  let _ : Model M := r.model
  refine ⟨r, ?_⟩
  intro P hp
  change D P
  induction hp with
  | mem ha ht => exact Model.c_mem ha (coded_term r ht)
  | eq hf hg => exact Model.c_eq (coded_term r hf) (coded_term r hg)
  | lt hf hg => exact Model.c_lt (coded_term r hf) (coded_term r hg)
  | le hf hg => exact Model.c_le (coded_term r hf) (coded_term r hg)
  | and _ _ ih jh => exact Model.c_and ih jh
  | or _ _ ih jh => exact Model.c_or ih jh
  | imp _ _ ih jh => exact Model.c_imp ih jh
  | iff _ _ ih jh => exact Model.c_iff ih jh
  | neg _ ih => exact Model.c_not ih
  | @ex R _ ih => exact proj R ih
  | @all R _ ih =>
    have h := Model.c_not (f := fun x => ∃ y, ¬ R x y)
      (proj (fun x y => ¬ R x y) (Model.c_not ih))
    simpa only [not_exists, not_not] using h

end Positive_Trees.RCA
