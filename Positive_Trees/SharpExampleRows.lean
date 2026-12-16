module

public import Positive_Trees.PAFamily
public import Positive_Trees.RandomStep

@[expose] public section

namespace Positive_Trees.SharpExample

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code DNCFamily

private def diag (e : ℕ) := eval (ofNat Code e) e

/-- An offset within the forbidden group gives a single forbidden block. -/
private theorem reindex (b j : ℕ) :
    ∃ a : ℕ → ℕ, Primrec a ∧ ∀ e z, z ∈ diag e → j + b * z ∈ diag (a e) := by
  have hd : Partrec diag := eval_part.comp (.ofNat Code) .id
  have hm : Computable₂ (fun _ : ℕ => fun z : ℕ => j + b * z) :=
    (Primrec.nat_add.comp (.const j) (Primrec.nat_mul.comp (.const b) .snd)).to_comp
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp (hd.map hm))
  let a (e : ℕ) := encode (curry (Code.comp c Code.left) e)
  refine ⟨a, Primrec.encode.comp (primrec₂_curry.comp (.const _) .id), ?_⟩
  intro e z hz
  unfold diag
  rw [show ofNat Code (a e) = curry (Code.comp c Code.left) e from ofNat_encode _, eval_curry]
  simp [eval]
  change j + b * z ∈ (Part.some e).bind (eval c)
  rw [hc]
  exact Part.mem_bind (Part.mem_some e) (Part.mem_map _ hz)

private def rows (a : ℕ → ℕ → ℕ) (r b e n : ℕ) : Bool :=
  decide (∀ j < b, codes r (a j e) n = true)

private theorem uniform {a : ℕ → ℕ → ℕ} (ha : ∀ j, Primrec (a j)) (r b : ℕ) :
    Computable₂ (rows a r b) := by
  induction b with
  | zero => exact (Computable.const true).to₂.of_eq (by simp [rows])
  | succ b ih =>
    have hc := (DNCFamily.uniform r).comp ((ha b).to_comp.comp
      (Computable.fst (α := ℕ) (β := ℕ))) .snd
    apply (Primrec.and.to_comp.comp ih hc).to₂.of_eq
    intro p
    simp only [rows, Nat.forall_lt_succ_right]
    simp

private theorem mem_rows (a : ℕ → ℕ → ℕ) (r b e : ℕ) (w : Word) :
    unpack (rows a r b e) w ↔ ∀ j < b, unpack (codes r (a j e)) w := by
  simp [unpack, rows]

private theorem closed_rows (a : ℕ → ℕ → ℕ) (r b e : ℕ) :
    Closed (unpack (rows a r b e)) := by
  intro s t h ht
  rw [mem_rows] at ht ⊢
  exact fun j hj => DNCFamily.closed _ _ h (ht j hj)

private theorem path_rows (a : ℕ → ℕ → ℕ) (r b e : ℕ) (x : RealCode) :
    Path (unpack (rows a r b e)) x ↔ ∀ j < b, Path (unpack (codes r (a j e))) x := by
  simp only [Path, mem_rows]
  exact ⟨fun h j hj n => h n j hj, fun h n j hj => h j hj n⟩

open MeasureTheory Fair

private theorem loss (r e : ℕ) :
    μ.real {x | Path (unpack (codes r e)) x}ᶜ ≤ 1 / (2 : ℝ)^r := by
  rw [probReal_compl_eq_one_sub (compact_paths _).isClosed.measurableSet, sub_le_comm]
  have h : 1 - 1 / (2 : ℝ)^r = (2^r - 1) / 2^r := by
    rw [sub_div, div_self (by positivity)]
  rw [h]
  apply measure_ge_of_levels (DNCFamily.closed r e)
  intro n
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (width _ _ : ℝ)]
  have hone : 1 ≤ 2^r := Nat.one_le_two_pow
  exact_mod_cast DNCFamily.bound r e n

private theorem mass (a : ℕ → ℕ → ℕ) (r b e : ℕ) :
    1 - b / (2 : ℝ)^r ≤ μ.real {x | Path (unpack (rows a r b e)) x} := by
  let bad (j : Fin b) := {x | Path (unpack (codes r (a j e))) x}ᶜ
  rw [sub_le_comm, ← probReal_compl_eq_one_sub (compact_paths _).isClosed.measurableSet]
  have sub : {x | Path (unpack (rows a r b e)) x}ᶜ ⊆ ⋃ j, bad j := by
    intro x hx
    by_contra hn
    apply hx
    refine (path_rows _ _ _ _ _).mpr fun j hj => ?_
    by_contra h
    exact hn (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩)
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le bad).trans
  calc
    _ ≤ ∑ _j : Fin b, 1 / (2 : ℝ)^r := Finset.sum_le_sum fun j _ => loss _ _
    _ = _ := by simp [div_eq_mul_inv]

theorem family (r : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ e, Closed (unpack (c e))) ∧
      (∀ e, 1 - b / (2 : ℝ)^r ≤ μ.real {x | Path (unpack (c e)) x}) ∧
      ∀ e x, Path (unpack (c e)) x → block x r / b ∉ eval (ofNat Code e) e := by
  choose a ha hs using reindex b
  refine ⟨rows a r b, uniform ha _ _, closed_rows _ _ _, mass _ _ _, ?_⟩
  intro e x hx h
  have hp := (path_rows _ _ _ _ _).mp hx _ (Nat.mod_lt (block x r) hb)
  apply (path_iff _ _ _).mp hp
  simpa only [diag, Nat.mod_add_div] using hs (block x r % b) e _ h

end Positive_Trees.SharpExample
