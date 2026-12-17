module

public import Positive_Trees.RCADensityBits

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse Classical

variable {M : Type} [Model M] {s b H n x : M} {T R : M → Prop} {c d : M}

/-- Scaled count of completions with a zero block. Each constrained bit
already read doubles the weight on the surviving prefixes. -/
noncomputable def block (H s b x : M) : M :=
  if Blank s b x then E (H - ht x + (min (ht x) b - s)) else 0

theorem block_mass (H s b : M) : Mass H (block H s b) := by
  refine ⟨by unfold block Blank OneBit; internal, ?_⟩
  intro n hn x hx
  have l : Blank s b (2*x) ↔ Blank s b x := by
    simpa using (blank_child (s := s) (b := b) hx.pos zero_le_one)
  have r := blank_child (s := s) (b := b) hx.pos (le_refl (1 : M))
  rw [hx.eq] at r
  unfold block
  rw [l,r,hx.eq,hx.l.eq,hx.r.eq]
  by_cases z : Blank s b x
  · rw [ite_eq_left z,ite_eq_left z,Mass.step hn]
    by_cases inside : s ≤ n ∧ n < b
    · rw [ite_eq_right (fun h => one_ne_zero (h.2 inside.1 inside.2)), add_zero,
        min_eq_left inside.2.le,min_eq_left (succ_le.mpr inside.2),
        add_comm n 1, add_tsub_assoc_of_le inside.1]
      rw [add_comm 1 n, add_assoc]
    have outside : s ≤ n → n < b → (1 : M) = 0 :=
      fun h h' => (inside ⟨h,h'⟩).elim
    have eq : min (n+1) b - s = min n b - s := by
      rcases lt_or_ge n s with lt|le
      · rw [tsub_eq_zero_of_le ((min_le_left _ _).trans (succ_le.mpr lt)),
          tsub_eq_zero_of_le ((min_le_left _ _).trans lt.le)]
      have ge := le_of_not_gt fun h => inside ⟨le,h⟩
      rw [min_eq_right ge,min_eq_right (ge.trans le_self_add)]
    rw [ite_eq_left ⟨z,outside⟩,eq,add_right_comm _ 1,E_succ,two_mul]
  simp [z]

theorem block_before (H b : M) (hs : ht x ≤ s) :
    block H s b x = E (H - ht x) := by
  rw [block, ite_eq_left (blank_before hs), tsub_eq_zero_of_le ((min_le_left _ _).trans hs),
    add_zero]

theorem block_tip (hb : b ≤ H) (hx : At H x) :
    block H s b x = if Blank s b x then E (b-s) else 0 := by
  rw [block,hx.eq,tsub_self,zero_add,min_eq_right hb]

/-- Removing nodes only within a block costs at most its relative mass. -/
theorem loss (hb : b ≤ H) (ct : Counts T H c) (cr : Counts R H d)
    (sub : ∀ x, At H x → T x → ¬ R x → Blank s b x) :
    E (b-s) * get c 1 ≤ E (b-s) * get d 1 + E H := by
  have h := (Mass.count ct le_rfl).scale (E (b-s))
  have g := ((Mass.count cr le_rfl).scale (E (b-s))).sum (block_mass H s b)
  have tip (x) (hx : At H x) : E (b-s) * get c x ≤ E (b-s) * get d x + block H s b x := by
    by_cases tx : T x
    · rw [ct.tip _ hx.pos hx.eq tx,mul_one]
      by_cases rx : R x
      · rw [cr.tip _ hx.pos hx.eq rx,mul_one]
        exact le_self_add
      rw [block_tip hb hx, ite_eq_left (sub x hx tx rx)]
      exact le_add_self
    rw [ct.off _ hx.pos hx.eq.le tx,mul_zero]
    exact zero_le
  simpa only [block_before H b (ht_one.trans_le (zero_le (a := s))), ht_one, tsub_zero]
    using h.compare g tip zero_le at_one

/-- If the whole block is forbidden, every earlier prefix loses that fraction. -/
theorem excluded (hb : b ≤ H) (ct : Counts T H c)
    (miss : ∀ x, At H x → Blank s b x → ¬ T x) (hx : 0 < x) (hs : ht x ≤ s)
    (le : s ≤ b) :
    E (b-s) * get c x + E (H - ht x) ≤ E (b-s) * E (H - ht x) := by
  have h := ((Mass.count ct le_rfl).scale (E (b-s))).sum (block_mass H s b)
  have g := (Mass.capacity (le_refl H)).scale (E (b-s))
  have tip (y) (hy : At H y) :
      E (b-s) * get c y + block H s b y ≤ E (b-s) * E (H - ht y) := by
    rw [block_tip hb hy]
    by_cases z : Blank s b y
    · rw [ite_eq_left z,ct.off _ hy.pos hy.eq.le (miss y hy z),
        mul_zero,zero_add,hy.eq,tsub_self,E_zero,mul_one]
    rw [ite_eq_right z,add_zero]
    exact mul_le_mul_of_nonneg_left (Mass.upper ct hy.eq.le ⟨hy.pos,rfl⟩) zero_le
  simpa only [block_before H b hs] using
    h.compare g tip (hs.trans (le.trans hb)) ⟨hx,rfl⟩

end Positive_Trees.RCA.Density
