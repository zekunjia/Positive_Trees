module

public import Positive_Trees.RCASlack
public import Positive_Trees.RCAExactPaths
import all Positive_Trees.RCACompact

public section

namespace Positive_Trees.RCA

open Compact

section
variable {M : Type} [Model M] {a b k H c : M} {T R : M → Prop} {m : M → M → M}

private theorem joint_tests (dt : D T) (a b k : M) :
    D (fun z => Tests T a b (k+p₁ z) (units (p₁ z)) (p₂ z)) := by
  unfold Tests stop Compact.read width cap grid units
  internal

private theorem joint_read {f : M → M → M} (k : M)
    (ff : F (fun z => f (p₁ z) (p₂ z))) :
    F (fun z => Compact.read (k+p₁ z) (f (p₁ z) (stop (k+p₁ z) (p₂ z))) (p₂ z)) := by
  unfold Compact.read stop width grid
  internal

private theorem support_union (ha : 1 ≤ a) (hab : a ≤ b)
    (fm : ∀ p, F (m p))
    (flow : ∀ p n, TrialAt T a b (k+p) (units p) n (m p)) :
    Perfect (fun x => ∃ p, 0 < x ∧ 0 < m p x) := by
  have good (p : M) := flow_perfect_at (units_pos p) (fm p) ha hab (flow p)
  refine ⟨⟨fun _ h => h.choose_spec.1, ?_⟩, ⟨0,(good 0).2.1⟩, ?_, ?_⟩
  · intro x h hx
    rcases h with ⟨p,hp⟩ | ⟨p,hp⟩
    · exact ⟨p, (good p).1.2 x (.inl hp) hx⟩
    · exact ⟨p, (good p).1.2 x (.inr hp) hx⟩
  · rintro x ⟨p,hp⟩
    exact ((good p).2.2.1 x hp).imp (fun hh => ⟨p,hh⟩) (fun hh => ⟨p,hh⟩)
  · rintro x ⟨p,hp⟩
    obtain ⟨y,desc,l,r⟩ := (good p).2.2.2 x hp
    exact ⟨y,desc,⟨p,l⟩,⟨p,r⟩⟩

private theorem exact_cost (h : ∀ p : M, units p * E (2*H) ≤ get c 1 * E p) :
    E (grid k H - k) ≤ get c 1 := by
  rw [grid_root]
  by_contra bad
  have low := succ_le.mpr (lt_of_not_ge bad)
  let p := 2 * E (2*H)
  have clash : get c 1 * E p + E p ≤ get c 1 * E p + p := by
    calc
      _ = (get c 1 + 1) * E p := by ring
      _ ≤ 4 * E (2*H) * E p := mul_le_mul_of_nonneg_right low zero_le
      _ = (units p + 2) * E (2*H) := by rw [units_add_two]; ring
      _ = units p * E (2*H) + p := add_mul _ _ _
      _ ≤ _ := add_le_add_left (h p) p
  exact (lt_E p).not_ge (le_of_add_le_add_left clash)

end

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- Arithmetic comprehension produces a perfect subtree satisfying the entire
input cut bound. Its code is the union of supports of increasingly fine flows. -/
theorem exact_upper (r : ModelsRCA0 S) (h : Projection S) {a b k : M}
    (ha : 1 ≤ a) (hab : a ≤ b) : ExactAt S a b k := by
  let _ : Model M := r.model
  intro T dt tr hb
  have bt := (cutTest_iff r dt tr).mp hb
  let test (p : M) := Tests T a b (k+p) (units p)
  have dT : D T := dt
  have dtest : D (fun z => test (p₁ z) (p₂ z)) := joint_tests dT a b k
  have tt (p : M) : Tree (test p) := tests_tree _ _ _ _ _
  have hi (p : M) : Infinite (test p) := tests_infinite (finite_flow_at dT tr ha hab bt p)
  obtain ⟨f,hf,hp⟩ := uniform_paths r h (T := test) dtest tt hi
  let m (p x : M) := Compact.read (k+p) (f p (stop (k+p) x)) x
  have ff : F (fun z => f (p₁ z) (p₂ z)) := hf
  have mf : F (fun z => m (p₁ z) (p₂ z)) := joint_read (f := f) k ff
  have fm (p : M) : F (m p) := c_comp₂ (f := m) mf (Model.c_const p) Model.c_id
  have flow (p n : M) : TrialAt T a b (k+p) (units p) n (m p) :=
    path_trial (c_comp₂ (f := f) ff (Model.c_const p) Model.c_id) (hp p) n
  let R (x : M) := ∃ p, 0 < x ∧ 0 < m p x
  have dr : Coded S R := h (fun x p => 0 < x ∧ 0 < m p x)
    (Model.c_and (Model.c_lt (Model.c_const 0) (Model.c_fst Model.c_id))
      (Model.c_lt (Model.c_const 0) (c_comp₂ (f := m) mf (Model.c_snd Model.c_id)
        (Model.c_fst Model.c_id))))
  have pr : Perfect R := support_union ha hab fm flow
  refine ⟨R,dr,?_,pr,(cutTest_iff r dr pr.1).mpr ?_⟩
  · rintro x ⟨p,xp,mp⟩
    by_contra no
    exact mp.ne' (((flow p (ht x)).2.1 x xp le_rfl).1 no)
  intro H c hc
  exact exact_cost fun p => shifted_cost pr.1 ha hab (fm p) (flow p)
    (fun _ xp mp => ⟨p,xp,mp⟩) hc

end Positive_Trees.RCA
