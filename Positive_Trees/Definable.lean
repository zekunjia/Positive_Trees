module

public import Positive_Trees.Forcing
public import Mathlib.Data.Set.Countable

@[expose] public section
namespace Positive_Trees.Forcing

def Definable (P : RealCode → Prop) : Prop :=
  ∃ φ : Formula, ∀ x, φ.Holds x ↔ P x

namespace Definable

variable {P Q : RealCode → Prop}

theorem of_iff (h : Definable P) (he : ∀ x, P x ↔ Q x) : Definable Q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ,fun x => (hφ x).trans (he x)⟩

theorem const (p : Prop) : Definable (fun _ => p) :=
  ⟨.atom (fun _ => p),by simp [Formula.Holds]⟩

theorem neg (h : Definable P) : Definable (fun x => ¬P x) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨.neg φ, by simp [Formula.Holds,hφ]⟩

theorem and (h : Definable P) (g : Definable Q) : Definable (fun x => P x ∧ Q x) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  refine ⟨.conj (fun n => if n = 0 then φ else ψ),fun x => ?_⟩
  rw [Formula.Holds]
  constructor
  · intro f
    exact ⟨(hφ x).mp (f 0),(hψ x).mp (f 1)⟩
  · intro pair n
    split
    · exact (hφ x).mpr pair.1
    · exact (hψ x).mpr pair.2

theorem imp (h : Definable P) (g : Definable Q) : Definable (fun x => P x → Q x) :=
  (h.and g.neg).neg.of_iff (by simp)

theorem iff (h : Definable P) (g : Definable Q) : Definable (fun x => P x ↔ Q x) :=
  ((h.imp g).and (g.imp h)).of_iff (fun _ => iff_iff_implies_and_implies.symm)

variable {ι : Type} [Countable ι] {A : ι → RealCode → Prop}

theorem all (h : ∀ i, Definable (A i)) : Definable (fun x => ∀ i, A i x) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact (const True).of_iff (by simp)
  | inr hn =>
    obtain ⟨f,hf⟩ := exists_surjective_nat ι
    choose φ hφ using h
    refine ⟨.conj (fun n => φ (f n)),fun x => ?_⟩
    simp only [Formula.Holds,hφ]
    constructor
    · intro h i
      obtain ⟨n,rfl⟩ := hf i
      exact h n
    · exact fun g i => g (f i)

theorem ex (h : ∀ i, Definable (A i)) : Definable (fun x => ∃ i, A i x) :=
  (all (A := fun i x => ¬ A i x) fun i => (h i).neg).neg.of_iff (by simp)

end Definable
end Positive_Trees.Forcing
