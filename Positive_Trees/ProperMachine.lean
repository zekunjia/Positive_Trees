module

public import Positive_Trees.Proper

@[expose] public section

namespace Positive_Trees.Deficiency

open MeasureTheory Fair

/-- Machines are given by enumerating their graphs, with blank stages allowed. -/
abbrev Machine := ℕ → Option (Word × Word)

def Describes (M : Machine) (p v : Word) : Prop :=
  ∃ n, M n = some (p, v)

/-- Prefix freeness and single-valuedness of the enumerated graph. -/
def Free (M : Machine) : Prop :=
  ∀ ⦃p v q w⦄, Describes M p v → Describes M q w → p <+: q → (p, v) = (q, w)

structure Optimal (M : Machine) : Prop where
  computable : Computable M
  free : Free M
  simulate : ∀ N : Machine, Computable N → Free N →
    ∃ d, ∀ p v, Describes N p v → ∃ q, Describes M q v ∧ q.length ≤ p.length + d

/-- Stage-bounded tests. The index i represents the positive deficiency bound i+1. -/
def tree (M : Machine) (i : ℕ) : Tree := fun t =>
  ∀ n < t.length, ∀ p v, M n = some (p, v) → v <+: t → v.length ≤ p.length + (i+1)

theorem closed (M : Machine) (i : ℕ) : Closed (tree M i) :=
  fun _ _ h ht n hn p v hv hs => ht n (hn.trans_le h.length_le) p v hv (hs.trans h)

/-- Along a path every description of every prefix obeys the same bound. -/
theorem path_iff {M : Machine} {i : ℕ} {x : RealCode} :
    Path (tree M i) x ↔
      ∀ n p, Describes M p (seg x n) → n ≤ p.length + (i+1) := by
  constructor
  · rintro hx n p ⟨m, hm⟩
    have h := hx (n+m+1) m (by simp) p _ hm (seg_mono x (by omega))
    simpa only [seg_length] using h
  · intro h n m _ p v hm hv
    have e : seg x v.length = v := cyl_anti hv (mem_seg.mpr rfl)
    exact h _ _ ⟨m, by rwa [e]⟩

private theorem disjoint_inputs {M : Machine} (hf : Free M) {a b : Word × Word}
    (ha : Describes M a.1 a.2) (hb : Describes M b.1 b.2) (ne : a ≠ b) :
    Disjoint (cylinder a.1) (cylinder b.1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ex : seg x a.1.length = a.1 := hx
  have ey : seg x b.1.length = b.1 := hy
  rcases le_total a.1.length b.1.length with h | h
  · apply ne (hf ha hb ?_)
    simpa only [ex, ey] using seg_mono x h
  · apply ne (hf hb ha ?_).symm
    simpa only [ex, ey] using seg_mono x h

/-- The bad output cylinders have at most a quarter of the total mass
of the corresponding disjoint input cylinders, already on each level. -/
theorem bound {M : Machine} (h : Optimal M) (i n : ℕ) :
    3 * 2^n ≤ 4 * width (tree M i) n := by
  classical
  let bad : Finset (Word × Word) :=
    ((Finset.range n).image fun j => (M j).getD ([], [])).filter fun a =>
      a.1.length + 2 ≤ a.2.length
  have spec (a : Word × Word) (ha : a ∈ bad) :
      Describes M a.1 a.2 ∧ a.1.length + 2 ≤ a.2.length := by
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨⟨j, ?_⟩, hl⟩
    cases hj : M j <;> simp [hj] at hl ⊢
  have sub : {x | tree M i (seg x n)}ᶜ ⊆ ⋃ a ∈ bad, cylinder a.2 := by
    intro x hx
    change ¬tree M i (seg x n) at hx
    unfold tree at hx
    push Not at hx
    obtain ⟨j, hj, p, v, he, hp, hl⟩ := hx
    rw [seg_length] at hj
    have hm : (p, v) ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, by simp [he]⟩, by dsimp; omega⟩
    exact Set.mem_biUnion hm (cyl_anti hp (mem_seg.mpr rfl))
  have disj : Set.PairwiseDisjoint (↑bad) (fun a : Word × Word => cylinder a.1) :=
    fun a ha b hb ne => disjoint_inputs h.free (spec a ha).1 (spec b hb).1 ne
  have est : 4 * μ.real {x | tree M i (seg x n)}ᶜ ≤ 1 := by
    calc
      _ ≤ 4 * ∑ a ∈ bad, μ.real (cylinder a.2) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono sub (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le bad (fun a => cylinder a.2))) (by norm_num)
      _ ≤ ∑ a ∈ bad, μ.real (cylinder a.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [cylinder_mass, cylinder_mass, ← mul_div_assoc, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        convert! pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (spec a ha).2 using 1
        rw [pow_add]
        norm_num
      _ = μ.real (⋃ a ∈ bad, cylinder a.1) :=
        (measureReal_biUnion_finset (μ := μ) disj
          (fun _ _ => (cylinder_clopen _).isClosed.measurableSet) (fun _ _ => measure_ne_top _ _)).symm
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [probReal_compl_eq_one_sub (closed_level _ _).measurableSet, level_mass] at est
  have h' : (3 : ℝ) / 4 ≤ (width (tree M i) n : ℝ) / 2^n := by linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (4 : ℝ)] at h'
  exact_mod_cast h'

theorem positive {M : Machine} (h : Optimal M) (i : ℕ) : Positive (tree M i) := by
  refine ⟨2, fun n => ?_⟩
  have := bound h i n
  omega

/-- Unary tag followed by the payload. -/
def tag (i : ℕ) (p : Word) : Word :=
  List.replicate i true ++ false :: p

@[simp] theorem tag_length (i : ℕ) (p : Word) :
    (tag i p).length = i + (p.length + 1) := by simp [tag]

theorem tag_prefix {i j : ℕ} {p q : Word} :
    tag i p <+: tag j q ↔ i = j ∧ p <+: q := by
  induction i generalizing j with
  | zero => cases j <;> simp [tag, List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [tag, List.replicate_succ]
    | succ j =>
      simp only [tag, List.replicate_succ, List.cons_append, List.cons_prefix_cons,
        true_and, Nat.succ.injEq]
      exact ih

theorem tag_prim : Primrec₂ tag := by
  have h : Primrec (fun n : ℕ => List.replicate n true) := by
    refine (Primrec.list_map Primrec.list_range (Primrec.const true).to₂).of_eq ?_
    intro n
    simp
  exact Primrec.list_append.comp (h.comp .fst) (Primrec.list_cons.comp (.const false) .snd)

end Positive_Trees.Deficiency
