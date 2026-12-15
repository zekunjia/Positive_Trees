module

public import Positive_Trees.PADefs
public import Positive_Trees.Relative

@[expose] public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code

/-- A finite-valued DNC function computes a function with the same range
bound avoiding any specified partial computable function. -/
theorem FiniteDNC.avoid {d : ℕ} {f : ℕ → ℕ} {O : Tapes}
    (hf : FiniteDNC d f) (ht : Total O f) {p : PF} (hp : Nat.Partrec p) :
    ∃ g, Total O g ∧ (∀ n, g n < d) ∧ ∀ n, g n ∉ p n := by
  obtain ⟨c, rfl⟩ := exists_code.mp hp
  let index := fun n => encode (curry (Code.comp c Code.left) n)
  have hi : Primrec index :=
    Primrec.encode.comp (primrec₂_curry.comp (.const _) .id)
  refine ⟨fun n => f (index n), ht.comp (.prim hi), fun n => hf.1 _, fun n => ?_⟩
  have h := hf.2 (index n)
  rw [show ofNat Code (index n) = curry (Code.comp c Code.left) n from ofNat_encode _,
    eval_curry] at h
  simp [eval] at h
  change f (index n) ∉ (Part.some n).bind (eval c) at h
  intro hv
  exact h (Part.mem_bind_iff.mpr ⟨n, Part.mem_some _, hv⟩)

end Positive_Trees
