module

public import Positive_Trees.RCAComprehension
public import Positive_Trees.RCAExact
public import Positive_Trees.RCAExactFull
public import Positive_Trees.RCAReverse

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- At every fixed exponent and bound except exponent one and bound one,
exact preservation is equivalent to arithmetical comprehension, even on pruned inputs. -/
theorem exact_at_iff (r : ModelsRCA0 S) {a b k : M} (ha : 1 ≤ a) (hab : a ≤ b)
    (nontriv : a < b ∨ 0 < k) :
    (ExactAt S a b k ↔ ModelsACA0 S) ∧ (PrunedExactAt S a b k ↔ ModelsACA0 S) := by
  have weaken : ExactAt S a b k → PrunedExactAt S a b k :=
    fun h T dt tr _ => h T dt tr
  have rev := fun h => (aca_iff_projection r).mpr (exact_reversal r ha hab nontriv h)
  have pos := fun h => exact_upper (k := k) r ((aca_iff_projection r).mp h) ha hab
  exact ⟨⟨fun h => rev (weaken h),pos⟩,⟨rev,fun h => weaken (pos h)⟩⟩

/-- Requiring exact preservation for every exponent and bound is equivalent to ACA₀. -/
theorem exact_preservation_iff (r : ModelsRCA0 S) :
    (∀ a b k : M, 1 ≤ a → a ≤ b → ExactAt S a b k) ↔ ModelsACA0 S :=
  ⟨fun h => (exact_at_iff r le_rfl le_rfl (.inr zero_lt_one)).1.mp
    (h 1 1 1 le_rfl le_rfl),
    fun h _ _ _ ha hab => exact_upper r ((aca_iff_projection r).mp h) ha hab⟩

/-- It suffices to preserve measure one half on pruned trees of the specified widths. -/
theorem half_width_iff (r : ModelsRCA0 S) :
    (∀ T, Coded S T → Tree T → Pruned T → CutTest S T 1 1 1 →
      (∀ n, ∃ c, Reverse.Counts T (n+1) c ∧ get c 1 = E n + (n+1)) →
      ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ CutTest S R 1 1 1) ↔
      ModelsACA0 S :=
  ⟨fun h => (aca_iff_projection r).mpr (half_width_reversal r h),
   fun h T dt tr _ hb _ => exact_upper r ((aca_iff_projection r).mp h)
    le_rfl le_rfl T dt tr hb⟩

end Positive_Trees.RCA
