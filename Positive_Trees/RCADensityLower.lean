module

public import Positive_Trees.RCADensityCoding

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

section
variable {M : Type} [Arithmetic M]

def ThreeQuarters (T : M → Prop) : Prop :=
  ∀ H c, Counts T H c → 3 * E H ≤ 4 * get c 1

def Restricted (T : M → Prop) : Prop :=
  ThreeQuarters T ∧ ∀ x, EvenOnes x → T x

end

variable {M : Type} [Model M] {P : M → M → Prop} {H : M}

private theorem initial {c : M} (ct : Counts (Slice P 0) H c) : E H ≤ get c 1 := by
  have ht (x) (hx : At H x) : E (H - ht x) ≤ get c x := by
    rw [ct.tip _ hx.pos hx.eq ⟨hx.pos,by simp⟩,hx.eq,tsub_self,E_zero]
  simpa using (Mass.capacity le_rfl).compare (Mass.count ct le_rfl) ht zero_le at_one

/-- Telescope the geometric loss, keeping the tail term for the induction step. -/
theorem slice_lower (dp : D (fun z => P (p₁ z) (p₂ z))) (H : M) :
    ∃ c, Counts (Slice P H) H c ∧ 3 * E H ≤ 4 * get c 1 := by
  have ds := slice_code dp
  obtain ⟨u,du,ct,_⟩ := leastF (P := fun i c => Counts (Slice P i) H c)
    (family_code ds (by internal) (by internal) (by internal))
    (fun i => counts (rel_code ds (Model.c_const i) Model.c_id) (slice_tree P i) H)
  let Q (i : M) := E i * (3 * E H) + E H ≤ E i * (4 * get (u i) 1)
  have iter : ∀ i, Q i := by
    refine ind (by unfold Q; internal) ?_ ?_
    · unfold Q
      rw [E_zero,one_mul,one_mul,show 3 * E H + E H = 4 * E H by ring]
      exact mul_le_mul_of_nonneg_left (initial (ct 0)) zero_le
    intro i ih
    have cost := slice_loss (ct i) (ct (i+1))
    have scale : E (i+3) = 8 * E i := by
      rw [show i+3 = i+1+1+1 by ring, E_succ,E_succ,E_succ]
      ring
    rw [scale] at cost
    unfold Q
    rw [E_succ]
    apply le_of_add_le_add_right (a := E H)
    calc
      _ = 2 * (E i * (3 * E H) + E H) := by ring
      _ ≤ 2 * (E i * (4 * get (u i) 1)) := mul_le_mul_of_nonneg_left ih zero_le
      _ = 8 * E i * get (u i) 1 := by ring
      _ ≤ 8 * E i * get (u (i+1)) 1 + E H := cost
      _ = _ := by ring
  exact ⟨_,ct H,le_of_mul_le_mul_left (le_self_add.trans (iter H)) (E_pos H)⟩

theorem coding_restricted (dp : D (fun z => P (p₁ z) (p₂ z))) : Restricted (Coding P) := by
  refine ⟨?_, coding_even P⟩
  intro H c ct
  obtain ⟨d,cr,low⟩ := slice_lower dp H
  apply low.trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine (Mass.count cr le_rfl).compare (Mass.count ct le_rfl) ?_ zero_le at_one
  intro x hx
  by_cases tx : Slice P H x
  · have h : Coding P x := by unfold Coding; rwa [hx.eq]
    rw [cr.tip _ hx.pos hx.eq tx,ct.tip _ hx.pos hx.eq h]
  rw [cr.off _ hx.pos hx.eq.le tx]
  exact zero_le

end Positive_Trees.RCA.Density
