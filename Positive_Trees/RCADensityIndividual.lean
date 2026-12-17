module

public import Positive_Trees.RCADensityCounts

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

section
variable {M : Type} [Model M] {T : M → Prop} {a b n k H : M} {u : M → M}

private def ExInd (M : Type) [Model M] : Prop :=
  ∀ P : M → M → Prop, D (fun z => P (p₁ z) (p₂ z)) →
    (∃ y, P 0 y) → (∀ i, (∃ y, P i y) → ∃ y, P (i+1) y) → ∀ i, ∃ y, P i y

private def Fail (u : M → M) (b x H : M) : Prop :=
  ht x ≤ H ∧ b * get (u H) x + E (H - ht x) ≤ b * E (H - ht x)

private theorem persist (ct : ∀ H, Counts T H (u H)) {x : M} (hx : 0 < x)
    (f : Fail u b x n) (le : n ≤ H) : Fail u b x H := by
  have eq : E (H - ht x) = E (H-n) * E (n - ht x) := by
    rw [← E_add, tsub_add_tsub_cancel le f.1]
  refine ⟨f.1.trans le, ?_⟩
  rw [eq]
  calc
    _ ≤ b * (E (H-n) * get (u n) x) + E (H-n) * E (n-ht x) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (Mass.refine_count (ct H) (ct n) le f.1 ⟨hx,rfl⟩) zero_le) _
    _ = E (H-n) * (b * get (u n) x + E (n-ht x)) := by ring
    _ ≤ E (H-n) * (b * E (n-ht x)) := mul_le_mul_of_nonneg_left f.2 zero_le
    _ = _ := by ring

private theorem common (ex : ExInd M) (du : F u) (ct : ∀ H, Counts T H (u H))
    (ha : 1 ≤ a) (bad : ∀ x, ¬ Good T a b x) (n : M) :
    ∃ H, n ≤ H ∧ All n (fun x => Fail u b x H) := by
  have miss (x) (hx : At n x) : ∃ H, Fail u b x H := by
    by_contra h
    apply bad x
    refine ⟨hx.pos, fun H c le ch => le_of_not_gt fun lt => h ⟨H, le, ?_⟩⟩
    have cm := Mass.refine_count (ct H) ch le_rfl le ⟨hx.pos,rfl⟩
    rw [tsub_self, E_zero, one_mul] at cm
    exact (add_le_add (mul_le_mul_of_nonneg_left cm zero_le)
      (le_mul_of_one_le_left zero_le ha)).trans lt.le
  let P (i H : M) := n ≤ H ∧ ∀ x < i, At n x → Fail u b x H
  refine ex P (by unfold P At Fail; internal) ⟨n, le_rfl, by simp⟩ ?_ (E (n+1))
  rintro i ⟨H,le,ok⟩
  by_cases hi : At n i
  · obtain ⟨L,hL⟩ := miss i hi
    refine ⟨max H L, le.trans (le_max_left _ _), ?_⟩
    intro x hx ax
    rcases (lt_succ.mp hx).eq_or_lt with rfl|lt
    · exact persist ct ax.pos hL (le_max_right _ _)
    exact persist ct ax.pos (ok x lt ax) (le_max_left _ _)
  refine ⟨H,le,?_⟩
  intro x hx ax
  exact ok x ((lt_succ.mp hx).lt_of_ne fun e => hi (e ▸ ax)) ax

private theorem drop_level (ct : ∀ H, Counts T H (u H)) (le : n ≤ H)
    (low : E n ≤ k * get (u n) 1) (fail : All n (fun x => Fail u b x H)) :
    k*b * get (u H) 1 + E H ≤ k*b * get (u n) 1 * E (H-n) := by
  have step : b * get (u H) 1 + E (H-n) * get (u n) 1 ≤ b * E (H-n) * get (u n) 1 := by
    have m := Mass.count (ct n) le_rfl
    refine (((Mass.count (ct H) le).scale b).sum (m.scale (E (H-n)))).compare
      (m.scale (b * E (H-n))) ?_ zero_le at_one
    intro x hx
    by_cases h : T x
    · rw [(ct n).tip _ hx.pos hx.eq h, mul_one, mul_one]
      simpa only [hx.eq] using (hx.use fail).2
    rw [(ct H).off _ hx.pos (hx.eq.trans_le le) h, (ct n).off _ hx.pos hx.eq.le h]
    simp
  calc
    _ = k*b * get (u H) 1 + E (H-n) * E n := by rw [← E_add, tsub_add_cancel_of_le le]
    _ ≤ k*b * get (u H) 1 + E (H-n) * (k * get (u n) 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left low zero_le) _
    _ = k * (b * get (u H) 1 + E (H-n) * get (u n) 1) := by ring
    _ ≤ k * (b * E (H-n) * get (u n) 1) := mul_le_mul_of_nonneg_left step zero_le
    _ = _ := by ring

private theorem find (ex : ExInd M) (dt : D T) (tr : Tree T) (pos : Positive T)
    (ha : 1 ≤ a) (b : M) : ∃ x, Good T a b x := by
  obtain ⟨k,low⟩ := pos
  obtain ⟨u,du,ct⟩ := count_function dt tr
  by_contra! bad
  let P (j n : M) := k*b * get (u n) 1 + j * E n ≤ k*b * E n
  have iter : ∀ j, ∃ n, P j n := by
    refine ex P (by unfold P; internal) ⟨0, ?_⟩ ?_
    · unfold P
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (by simpa using Mass.upper (ct 0) le_rfl at_one) zero_le
    rintro j ⟨n,ih⟩
    obtain ⟨H,le,miss⟩ := common ex du ct ha bad n
    have step := drop_level ct le (low n _ (ct n)) miss
    refine ⟨H, ?_⟩
    unfold P
    have prod : E n * E (H-n) = E H := by rw [← E_add, add_tsub_cancel_of_le le]
    calc
      _ = (k*b * get (u H) 1 + E H) + j * E H := by ring
      _ ≤ k*b * get (u n) 1 * E (H-n) + j * E H := add_le_add_left step _
      _ = (k*b * get (u n) 1 + j * E n) * E (H-n) := by
        rw [add_mul, mul_assoc j, prod]
      _ ≤ k*b * E n * E (H-n) := mul_le_mul_of_nonneg_right ih zero_le
      _ = _ := by rw [mul_assoc (k*b), prod]
  obtain ⟨n,h⟩ := iter (k*b+1)
  exact (mul_lt_mul_of_pos_right (lt_succ.mpr (le_refl (k*b))) (E_pos n)).not_ge
    (le_add_self.trans h)

end

/-- Individual high-density cylinders for each internal rational accuracy a/b. -/
theorem individual {M : Type} [Arithmetic M] {S : Set (Set M)} (r : ModelsRCA0 S)
    {T : M → Prop} (dt : Coded S T) (tr : Tree T) (pos : Positive T)
    {a b : M} (ha : 1 ≤ a) (_hab : a < b) : ∃ x, Good T a b x := by
  let _ : Model M := r.model
  apply find _ dt tr pos ha
  intro P dp
  exact r.induction (P := fun i => ∃ y, P i y)
    ⟨P, Matrix.param (P := fun z => P (p₁ z) (p₂ z)) dp Term.var, fun _ => Iff.rfl⟩

end Positive_Trees.RCA.Density
