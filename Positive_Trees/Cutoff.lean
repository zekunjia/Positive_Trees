module

public import Positive_Trees.Definable

@[expose] public section
namespace Positive_Trees.Forcing.Frame

variable {P : Type*} [Preorder P] {F : Frame P} {p q : P} {V W : RealCode → Prop}

def Ensures (F : Frame P) (p : P) (V : RealCode → Prop) : Prop :=
  ∃ φ, F.Forces φ p ∧ ∀ x, φ.Holds x → V x

theorem Ensures.mono (h : F.Ensures p V) (hq : q ≤ p) : F.Ensures q V := by
  obtain ⟨φ,hφ,hV⟩ := h
  exact ⟨φ,F.persistent φ hq hφ,hV⟩

theorem Ensures.imp (h : F.Ensures p V) (hw : ∀ x, V x → W x) : F.Ensures p W := by
  obtain ⟨φ,hφ,hV⟩ := h
  exact ⟨φ,hφ,fun x hx => hw x (hV x hx)⟩

theorem Ensures.realize (h : F.Ensures p V) : ∃ x, F.complete p x ∧ V x := by
  obtain ⟨φ,hφ,hV⟩ := h
  obtain ⟨c,x,h0,_,hc,_,ht⟩ := F.truth p (fun _ => φ)
  exact ⟨x,h0 ▸ hc 0,hV x ((ht 0).mpr ⟨0,h0.symm ▸ hφ⟩)⟩

theorem Ensures.cutoff {U : ℕ → RealCode → Prop}
    (h : F.Ensures p (fun x => ∃ n, U n x)) (hu : ∀ n, Definable (U n)) :
    ∃ q, q ≤ p ∧ ∃ n, F.Ensures q (U n) := by
  obtain ⟨φ,hφ,hV⟩ := h
  choose ψ hψ using hu
  obtain ⟨c,x,h0,ha,_,_,ht⟩ := F.truth p (Nat.casesOn · φ ψ)
  obtain ⟨n,hn⟩ := hV x ((ht 0).mpr ⟨0,h0.symm ▸ hφ⟩)
  obtain ⟨j,hj⟩ := (ht (n+1)).mp ((hψ n x).mpr hn)
  exact ⟨c j,h0 ▸ ha (Nat.zero_le j),n,ψ n,hj,fun y => (hψ n y).mp⟩

end Positive_Trees.Forcing.Frame
