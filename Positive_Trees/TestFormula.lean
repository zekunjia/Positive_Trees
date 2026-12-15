module

public import Positive_Trees.Definable
public import Positive_Trees.Clopens

@[expose] public section
namespace Positive_Trees.Packet
open Forcing

variable {E : RealCode → Family}

theorem definable_failure (he : ∀ V, Definable (fun G => E G V))
    (H : Set RealCode) (t p q n : ℕ) (C : RealCode → Fin t) :
    Definable (fun G => q * (failure (E G) H n C).card < p * t^(2^n)) := by
  classical
  have pred (A : Finset (Hit.Group n → Fin t)) :
      Definable (fun G => failure (E G) H n C = A) := by
    apply (Definable.all (A := fun z G => ¬E G (selection H C z) ↔ z ∈ A)
      fun z => (he _).neg.iff (.const (z ∈ A))).of_iff
    intro G
    simp [Finset.ext_iff, failure]
  apply (Definable.ex (A := fun A G =>
      failure (E G) H n C = A ∧ q * A.card < p * t^(2^n))
      fun A => (pred A).and (.const _)).of_iff
  intro
  simp

theorem definable_test (he : ∀ V, Definable (fun G => E G V))
    (H : Set RealCode) (t p q n d : ℕ) :
    Definable (fun G => test (E G) H t p q n d) := by
  induction d generalizing H with
  | zero =>
    let : Countable {C : RealCode → Fin t // Coloring C} :=
      (coloring_countable t).to_subtype
    apply (Definable.all (A := fun C : {C : RealCode → Fin t // Coloring C} =>
      fun G => q * (failure (E G) H n C.val).card < p * t^(2^n))
      fun C => definable_failure he H t p q n C.val).of_iff
    intro G
    simp [test]
  | succ d ih =>
    simp only [test]
    apply Definable.all
    intro s
    apply Definable.ex
    intro N
    apply Definable.all
    intro L
    apply Definable.imp (.const _)
    apply Definable.all
    intro A
    exact Definable.imp (.const _) (ih _)

theorem definable_passes (he : ∀ V, Definable (fun G => E G V)) (d : ℕ) :
    Definable (fun G => passes (E G) d) := by
  unfold passes
  apply Definable.all
  intro t
  apply Definable.imp (.const _)
  apply Definable.all
  intro p
  apply Definable.all
  intro q
  apply Definable.imp (.const _)
  apply Definable.imp (.const _)
  apply Definable.ex
  intro N
  apply Definable.all
  intro n
  exact Definable.imp (.const _) (definable_test he ∅ t p q n d)

end Positive_Trees.Packet
