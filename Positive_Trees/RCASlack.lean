module

public import Positive_Trees.RCAPreservation
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA

section
variable {M : Type} [Arithmetic M] (S : Set (Set M))

/-- The lower bound (u/v)·2⁻ᵏ on the costs of all internal cuts. -/
def FractionTest (T : M → Prop) (a b k u v : M) : Prop :=
  ∀ H, ∀ A, Coded S A → ∀ C, Coded S C → Cut T H A C → ∀ d, CutCost A C a b k H d →
    u * E (grid k H - k) ≤ v * get d 1

def FractionAt (u v : M) : Prop :=
  ∀ T, Coded S T → Tree T → ∀ a b k, 1 ≤ a → a ≤ b → CutTest S T a b k →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ FractionTest S R a b k u v

def PreserveFractions : Prop := ∀ u v, 0 < u → u < v → FractionAt S u v

end

section
variable {M : Type} [Model M] {a b k p H c u v : M} {T R : M → Prop} {m : M → M}

theorem shifted_cost (tr : Tree R) (ha : 1 ≤ a) (hab : a ≤ b)
    (fm : F m) (flow : ∀ n, TrialAt T a b (k+p) (units p) n m)
    (sub : ∀ x, 0 < x → 0 < m x → R x) (h : Certificate R a b k H c) :
    units p * E (2*H) ≤ get c 1 * E p := by
  obtain ⟨d,hd,he⟩ := scale_up tr ha hab p h
  rw [← he]
  exact flow_cost fm ha hab flow (fun x hx => hd x (sub x hx.1 hx.2))

private theorem root_fraction (lt : u < v) : u * 4 * E v ≤ v * units v := by
  have h : 2 * v ≤ 4 * E v := mul_le_mul (by norm_num) (lt_E v).le zero_le zero_le
  suffices u * 4 * E v + 2 * v ≤ v * units v + 2 * v from le_of_add_le_add_right this
  calc
    _ ≤ u * 4 * E v + 4 * E v := add_le_add_right h _
    _ = (u+1) * (4 * E v) := by ring
    _ ≤ v * (4 * E v) := mul_le_mul_of_nonneg_right (succ_le.mpr lt) zero_le
    _ = _ := by rw [← units_add_two]; ring

private theorem fraction_bound (lt : u < v)
    (cost : units v * E (2*H) ≤ get c 1 * E v) :
    u * E (grid k H - k) ≤ v * get c 1 := by
  apply le_of_mul_le_mul_right _ (E_pos v)
  rw [grid_root]
  calc
    _ = u * 4 * E v * E (2*H) := by ring
    _ ≤ v * units v * E (2*H) := mul_le_mul_of_nonneg_right (root_fraction lt) zero_le
    _ = v * (units v * E (2*H)) := by ring
    _ ≤ v * (get c 1 * E v) := mul_le_mul_of_nonneg_left cost zero_le
    _ = _ := by ring

end

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

/-- Weak König's lemma gives a perfect subtree retaining any prescribed
positive rational fraction below one, with the original exponent. -/
theorem preserve_fractions (r : ModelsRCA0 S) (w : WeakKonig S) :
    PreserveFractions S := by
  let _ : Model M := r.model
  have wk : WKL M := fun T dt tr hi => (path_iff_bitPath T).mpr (w T dt tr hi)
  intro u v _ lt T dt tr a b k ha hab hb
  obtain ⟨m,fm,h⟩ := compact_flow_at (T := T) wk dt
    (finite_flow_at (T := T) dt tr ha hab ((cutTest_iff r dt tr).mp hb) v)
  let R := fun x => 0 < x ∧ 0 < m x
  have dr : Coded S R := show D (fun x => 0 < x ∧ 0 < m x) by internal
  have pr : Perfect R := flow_perfect_at (units_pos v) fm ha hab h
  refine ⟨R,dr,?_,pr,?_⟩
  · intro x hx
    by_contra hnot
    exact hx.2.ne' (((h (ht x)).2.1 x hx.1 le_rfl).1 hnot)
  intro H A da C _ cut d cost
  obtain ⟨c,hc,le⟩ := certificate_of_cut (T := R) dr pr.1 da cut cost
  have hcost := shifted_cost pr.1 ha hab fm h (fun _ xp hp => ⟨xp,hp⟩) hc
  exact (fraction_bound (k := k) lt hcost).trans (mul_le_mul_of_nonneg_left le zero_le)

/-- For each fixed rational fraction in (0,1), preservation for all admissible
exponents and input bounds is equivalent to weak König's lemma. -/
theorem fraction_at_iff (r : ModelsRCA0 S) {u v : M} (hu : 0 < u) (lt : u < v) :
    FractionAt S u v ↔ WeakKonig S := by
  refine ⟨fun h => (classification r).2.2.1.mp ?_, fun w => preserve_fractions r w u v hu lt⟩
  rintro T dt tr ⟨a,b,k,ha,hab,hb⟩
  obtain ⟨R,dr,sub,pr,_⟩ := h T dt tr a b k ha hab hb
  exact ⟨R,dr,sub,pr⟩

theorem preserve_fractions_iff (r : ModelsRCA0 S) :
    PreserveFractions S ↔ WeakKonig S :=
  ⟨fun h => (fraction_at_iff r zero_lt_one one_lt_two).mp (h 1 2 zero_lt_one one_lt_two),
    preserve_fractions r⟩

/-- On one and the same tree, retaining every positive rational fraction below
one is equivalent to retaining the full bound. -/
theorem cutTest_iff_all_fractions {T : M → Prop} {a b k : M} :
    CutTest S T a b k ↔ ∀ u v, 0 < u → u < v → FractionTest S T a b k u v := by
  constructor
  · intro h u v _ lt H A da C dc cut d cost
    exact mul_le_mul lt.le (h H A da C dc cut d cost) zero_le zero_le
  intro h H A da C dc cut d cost
  let q := get d 1
  have pos : 0 < q+1 := zero_le.trans_lt (lt_succ.mpr le_rfl)
  have test := h (q+1) (q+1+1) pos (lt_succ.mpr le_rfl) H A da C dc cut d cost
  by_contra bad
  have low : q+1 ≤ E (grid k H - k) := succ_le.mpr (lt_of_not_ge bad)
  have impossible : (q+1+1)*q+1 ≤ (q+1+1)*q := by
    rw [show (q+1+1)*q+1 = (q+1)*(q+1) by ring]
    exact (mul_le_mul_of_nonneg_left low zero_le).trans test
  exact (lt_irrefl _ (succ_le.mp impossible))

end Positive_Trees.RCA
