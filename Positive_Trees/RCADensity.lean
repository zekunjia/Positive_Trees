module

public import Positive_Trees.RCADensityChoice
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- The fixed subtree in the restricted principle is itself coded and perfect. -/
theorem fixed_perfect (r : ModelsRCA0 S) : Coded S EvenOnes ∧ Perfect (EvenOnes (M := M)) := by
  let _ : Model M := r.model
  exact ⟨even_coded (M := M),even_perfect⟩

theorem restricted_positive {T : M → Prop} (h : Restricted T) : Positive T := by
  refine ⟨4, fun H c ct => ?_⟩
  exact (le_mul_of_one_le_left zero_le (show (1 : M) ≤ 3 by norm_num)).trans (h.1 H c ct)

/-- The complement of the accuracy test has a single existential block:
a later level paired with its finite count table. -/
theorem good_code (r : ModelsRCA0 S) (proj : Projection S) {T : M → Prop} (dt : Coded S T) :
    Coded S (fun z => Good T 1 (E (p₁ z + 3)) (p₂ z)) := by
  let _ : Model M := r.model
  let B (z w : M) := ht (p₂ z) ≤ p₁ w ∧ Counts T (p₁ w) (p₂ w) ∧
    E (p₁ z + 3) * get (p₂ w) (p₂ z) + 1 * E (p₁ w - ht (p₂ z)) <
      E (p₁ z + 3) * E (p₁ w - ht (p₂ z))
  have d : D (fun z => B (p₁ z) (p₂ z)) := by
    unfold B
    apply Model.c_and (by internal)
    exact Model.c_and (counts_code dt (by internal) (by internal)) (by internal)
  have no : D (fun z => ¬ ∃ w, B z w) := Model.c_not (proj B d)
  have eq (z) : Good T 1 (E (p₁ z + 3)) (p₂ z) ↔ 0 < p₂ z ∧ ¬ ∃ w, B z w := by
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun ⟨w,le,ct,lt⟩ => lt.not_ge (h _ _ le ct)⟩
    rintro ⟨hx,h⟩
    refine ⟨hx, fun H c le ct => le_of_not_gt fun lt => h ⟨pair H c,?_⟩⟩
    simpa only [B,p₁_pair,p₂_pair] using And.intro le (And.intro ct lt)
  simp_rw [eq]
  exact Model.c_and (by internal) no

theorem choose (aca : ModelsACA0 S) : Choice S Positive := by
  have r := aca.toModelsRCA0
  let _ : Model M := r.model
  intro T dt tr pos
  have all (i : M) : ∃ x, Good T 1 (E (i+3)) x := by
    apply individual r dt tr pos le_rfl
    rw [← E_zero]
    exact E_mono ((show (0 : M) < 3 by norm_num).trans_le le_add_self)
  obtain ⟨f,df,ok,_⟩ := leastF (P := fun i x => Good T 1 (E (i+3)) x)
    (good_code r ((aca_iff_projection r).mp aca) dt) all
  exact ⟨f,df,ok⟩

theorem finite_of_choice (r : ModelsRCA0 S) {A : (M → Prop) → Prop}
    (h : Choice S A) : FiniteChoice S A := by
  let _ : Model M := r.model
  intro T dt tr a
  obtain ⟨f,df,ok⟩ := h T dt tr a
  exact singleton df ok

theorem reversal (r : ModelsRCA0 S) (h : FiniteChoice S Restricted) : ModelsACA0 S := by
  let _ : Model M := r.model
  apply (aca_iff_projection r).mpr
  intro P dp
  obtain ⟨g,dg,ok⟩ := h _ (coding_code (P := P) dp) (coding_tree P) (coding_restricted dp)
  exact decode dp dg ok

/-- Simultaneous density choice, also with finite candidate lists and also
restricted to trees of density at least three quarters containing the fixed
perfect tree of words with a one at every even position. -/
theorem classification (r : ModelsRCA0 S) :
    (Choice S Positive ↔ ModelsACA0 S) ∧
    (FiniteChoice S Positive ↔ ModelsACA0 S) ∧
    (Choice S Restricted ↔ ModelsACA0 S) ∧
    (FiniteChoice S Restricted ↔ ModelsACA0 S) := by
  have restrict (h : Choice S Positive) : Choice S Restricted :=
    fun T dt tr a => h T dt tr (restricted_positive a)
  have lists (h : FiniteChoice S Positive) : FiniteChoice S Restricted :=
    fun T dt tr a => h T dt tr (restricted_positive a)
  exact ⟨⟨fun h => reversal r (finite_of_choice r (restrict h)), choose⟩,
    ⟨fun h => reversal r (lists h), fun a => finite_of_choice r (choose a)⟩,
    ⟨fun h => reversal r (finite_of_choice r h), fun a => restrict (choose a)⟩,
    ⟨reversal r, fun a => finite_of_choice r (restrict (choose a))⟩⟩

end Positive_Trees.RCA.Density
