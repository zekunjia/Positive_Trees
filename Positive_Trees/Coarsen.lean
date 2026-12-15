module

public import Positive_Trees.Clopens
public import Positive_Trees.LabelSelection

@[expose] public section
namespace Positive_Trees.Packet

open Hit

/-- A dense family of fine assignments covers the coarser selections after
deleting a bounded number of fine cylinders. -/
theorem coarsen {t : ℕ} (ht : 2 ≤ t) (m : ℕ) {δ : ℚ} (hδ : 0 < δ) :
    ∃ s : ℕ, ∀ n ≥ m, ∀ D : Finset (Hit.Group n → Fin t),
      δ * (t : ℚ) ^ (2 ^ n) ≤ D.card →
      ∀ C : RealCode → Fin t, Coloring C →
      ∃ (A : Finset (Hit.Group n)) (C' : RealCode → Fin (2*t)), A.card ≤ s ∧ Coloring C' ∧
      ∀ b : Hit.Group m → Fin (2*t), ∃ z ∈ D, ∀ H : Set RealCode,
        selection (remove H A) C' b ⊆ selection H C z := by
  obtain ⟨s,hs⟩ := LabelSelection.select ht (Hit.Group m → Fin (2*t)) hδ
  refine ⟨s,?_⟩
  intro n hm D hD C hc
  let trunc (v : Hit.Group n) : Hit.Group m := fun i => v (Fin.castLE hm i)
  obtain ⟨A,π,z,ha,hz,_,hz'⟩ :=
    hs (Hit.Group n) D (by simpa [Hit.Group] using hD) (fun v b => b (trunc v))
  refine ⟨A,fun x => π (bits n x) (C x),ha,?_,?_⟩
  · obtain ⟨l,h⟩ := coloring_depth hc
    intro c
    refine ⟨max l n,fun x y e => ?_⟩
    change π (bits n x) (C x) = c ↔ π (bits n y) (C y) = c
    rw [shorter (le_max_right l n) e,h x y (shorter (le_max_left l n) e)]
  · intro b
    refine ⟨z b,hz b,?_⟩
    rintro H x ⟨hx,he⟩
    exact ⟨fun h => hx (Or.inl h),hz' _ (fun h => hx (Or.inr h)) b (C x) he.symm⟩

end Positive_Trees.Packet
