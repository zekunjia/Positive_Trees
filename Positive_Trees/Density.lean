module

public import Positive_Trees.DensityPerfect
public import Positive_Trees.DensitySelect

@[expose] public section

namespace Positive_Trees.Density

structure Family where
  tests : Test → Prop
  stages : Stages → Prop
  decisions : (Nat → Bool) → Prop
  words : (Nat → Word) → Prop
  lists : (Nat → List Word) → Prop

namespace Family

variable (F : Family)

structure Maps : Prop where
  failure : ∀ T, F.tests T → F.stages (failures T)
  pickWords : ∀ d, F.decisions d → ∀ h, F.words (select d h)
  single : ∀ f, F.words f → F.lists (fun i => [f i])
  encode : ∀ H, F.stages H → F.tests (codingTree H)
  read : ∀ H, F.stages H → ∀ C, F.lists C → F.decisions (decode H C)

def Projection : Prop :=
  ∀ H, F.stages H → ∃ d, F.decisions d ∧ Decides H d

def WordChoice (P : Test → Prop) : Prop :=
  ∀ T, F.tests T → P T → ∃ f, F.words f ∧ Choices T f

def ListChoice (P : Test → Prop) : Prop :=
  ∀ T, F.tests T → P T → ∃ C, F.lists C ∧ Lists T C

def Admissible (T : Test) : Prop := IsTree T ∧ Positive T

variable {F} {P : Test → Prop}

theorem from_projection (m : F.Maps) (hp : ∀ T, P T → Admissible T)
    (h : F.Projection) : F.WordChoice P := by
  intro T hT hP
  obtain ⟨ht, hpos⟩ := hp T hP
  obtain ⟨d, hd, hdec⟩ := h _ (m.failure T hT)
  exact ⟨_, m.pickWords d hd (exists_level ht hpos hdec), select_correct ht hpos hdec⟩

theorem to_lists (m : F.Maps) (h : F.WordChoice P) : F.ListChoice P := by
  intro T hT hP
  obtain ⟨f, hf, hgood⟩ := h T hT hP
  exact ⟨_, m.single f hf, singleton hgood⟩

theorem to_projection (m : F.Maps) (hr : ∀ T, Restricted T → P T)
    (h : F.ListChoice P) : F.Projection := by
  intro H hH
  obtain ⟨C, hC, hgood⟩ := h _ (m.encode H hH) (hr _ (coding_restricted H))
  exact ⟨_, m.read H hH C hC, decode_correct hgood⟩

theorem equivalences (m : F.Maps) (hp : ∀ T, P T → Admissible T)
    (hr : ∀ T, Restricted T → P T) :
    (F.Projection ↔ F.WordChoice P) ∧ (F.Projection ↔ F.ListChoice P) :=
  ⟨⟨from_projection m hp, fun h => to_projection m hr (to_lists m h)⟩,
   ⟨fun h => to_lists m (from_projection m hp h), to_projection m hr⟩⟩

theorem restricted_admissible (T : Test) (h : Restricted T) : Admissible T :=
  ⟨h.1, h.2.1.positive⟩

/-- Under the stated closure assumptions, choosing high-density cylinders at every
precision is equivalent to existential projection, even if a finite list containing
one correct choice is allowed at each precision. -/
theorem simultaneous (m : F.Maps) :
    ((F.Projection ↔ F.WordChoice Admissible) ∧ (F.Projection ↔ F.ListChoice Admissible)) ∧
    ((F.Projection ↔ F.WordChoice Restricted) ∧ (F.Projection ↔ F.ListChoice Restricted)) :=
  ⟨equivalences m (fun _ => id) restricted_admissible,
   equivalences m restricted_admissible (fun _ => id)⟩

end Family

end Positive_Trees.Density
