module

public import Positive_Trees.Oracles
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Positive_Trees

def PMinus (J : Set RealCode) : Prop :=
  ∀ z ∈ J, Closed (unpack z) → Positive (unpack z) →
    ∃ g ∈ J, ArraySolution (unpack z) g

def PPlain (J : Set RealCode) : Prop :=
  ∀ z ∈ J, Closed (unpack z) → Positive (unpack z) →
    ∃ r ∈ J, PerfectInside (unpack z) (unpack r)

def PPlus (J : Set RealCode) : Prop :=
  ∀ z ∈ J, Closed (unpack z) → Positive (unpack z) →
    ∃ r ∈ J, PerfectInside (unpack z) (unpack r) ∧ Positive (unpack r)

theorem PPlus.forget {J : Set RealCode} (h : PPlus J) : PPlain J := by
  intro z hz hc hp
  obtain ⟨r,hr,hi,_⟩ := h z hz hc hp
  exact ⟨r,hr,hi⟩

theorem ideal_of_chain {U : ℕ → Tapes} (hu : Monotone U) :
    IsIdeal (⋃ n, cone (U n)) := by
  intro A hA hsub
  have common : ∃ n, A ⊆ cone (U n) := by
    induction A, hA using Set.Finite.induction_on with
    | empty => exact ⟨0, Set.empty_subset _⟩
    | @insert x A _ _ ih =>
      obtain ⟨n,hn⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hsub)
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hsub (Set.mem_insert x A))
      exact ⟨max n m, Set.insert_subset (cone_mono (hu (le_max_right n m)) hm)
        (Set.Subset.trans hn (cone_mono (hu (le_max_left n m))))⟩
  obtain ⟨n,hn⟩ := common
  intro x hx
  apply Set.mem_iUnion.mpr
  refine ⟨n, Nat.RecursiveIn.subst hx ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hn hy

structure Step (I : ℕ → Tapes → Prop) : Prop where
  start : I 0 ∅
  idle : ∀ n O, I n O → I (n+1) O
  extend : ∀ n O, O.Finite → I n O → ∀ T, Closed T → Positive T →
    ∃ g, ArraySolution T g ∧ I (n+1) (insert (tape g) O)

namespace Construction

noncomputable def listing (O : Tapes) : ℕ → RealCode := by
  classical
  exact if h : O.Finite then
    (Set.countable_iff_exists_subset_range.mp (cone_countable h.countable)).choose
    else fun _ _ => false

theorem listing_complete {O : Tapes} (ho : O.Finite) {z : RealCode} (hz : z ∈ cone O) :
    ∃ e, listing O e = z := by
  unfold listing
  rw [dite_eq_left ho]
  exact (Set.countable_iff_exists_subset_range.mp (cone_countable ho.countable)).choose_spec hz

variable {I : ℕ → Tapes → Prop}

structure Stage (I : ℕ → Tapes → Prop) (n : ℕ) where
  tapes : Tapes
  finite : tapes.Finite
  good : I n tapes
  past : ℕ → Tapes

noncomputable def target {n : ℕ} (s : Stage I n) : Tree :=
  unpack (listing (if n.unpair.1 = n then s.tapes else s.past n.unpair.1) n.unpair.2)

def Next {n : ℕ} (s : Stage I n) (u : Stage I (n+1)) : Prop :=
  s.tapes ⊆ u.tapes ∧
  u.past = Function.update s.past n s.tapes ∧
  (Closed (target s) → Positive (target s) → ∃ g ∈ cone u.tapes, ArraySolution (target s) g)

theorem step_exists (h : Step I) {n : ℕ} (s : Stage I n) :
    ∃ u : Stage I (n+1), Next s u := by
  by_cases hv : Closed (target s) ∧ Positive (target s)
  · obtain ⟨g,hg,hi⟩ := h.extend n _ s.finite s.good _ hv.1 hv.2
    exact ⟨⟨_, s.finite.insert _, hi, Function.update s.past n s.tapes⟩,
      Set.subset_insert _ _, rfl, fun _ _ => ⟨g,.oracle _ (Set.mem_insert _ _),hg⟩⟩
  · exact ⟨⟨s.tapes, s.finite, h.idle n _ s.good, Function.update s.past n s.tapes⟩,
      Set.Subset.rfl, rfl, fun hc hp => (hv ⟨hc,hp⟩).elim⟩

noncomputable def stages (h : Step I) : (n : ℕ) → Stage I n
  | 0 => ⟨∅, Set.finite_empty, h.start, fun _ => ∅⟩
  | n+1 => (step_exists h (stages h n)).choose

theorem consecutive (h : Step I) (n : ℕ) : Next (stages h n) (stages h (n+1)) := by
  rw [stages]
  exact (step_exists h (stages h n)).choose_spec

theorem stable (h : Step I) (i n : ℕ) (hin : i < n) :
    (stages h n).past i = (stages h i).tapes := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [(consecutive h n).2.1]
    by_cases e : i = n
    · subst i
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne e]
      exact ih (by omega)

theorem scheduled_target (h : Step I) (i e : ℕ) :
    target (stages h (Nat.pair i e)) = unpack (listing (stages h i).tapes e) := by
  unfold target
  rw [Nat.unpair_pair]
  dsimp only
  split
  next he => rw [← he]
  next he => rw [stable h i _ (lt_of_le_of_ne (Nat.left_le_pair i e) he)]

noncomputable def model (h : Step I) : Set RealCode := ⋃ n, cone (stages h n).tapes

theorem serves (h : Step I) : PMinus (model h) := by
  intro z hz hc hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨e,he⟩ := listing_complete (stages h i).finite hi
  have ans := (consecutive h (Nat.pair i e)).2.2
  rw [scheduled_target, he] at ans
  obtain ⟨g,hg,hsol⟩ := ans hc hp
  exact ⟨g,Set.mem_iUnion.mpr ⟨_,hg⟩,hsol⟩

end Construction

open Construction in
/-- The ideal contains `z` and provides a sequence of distinct paths for every
positive tree coded in the ideal, but codes no perfect subtree of `unpack z`. -/
theorem separation_witness_of_step {I : ℕ → Tapes → Prop} (h : Step I)
    (z : RealCode) (hz : computes ∅ z)
    (exclusion : ∀ n O, I n O → ∀ r ∈ cone O, ¬ PerfectInside (unpack z) (unpack r)) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ z ∈ J ∧
      ∀ r ∈ J, ¬ PerfectInside (unpack z) (unpack r) := by
  refine ⟨model h, Set.countable_iUnion (fun n => cone_countable (stages h n).finite.countable),
    ideal_of_chain (monotone_nat_of_le_succ fun n => (consecutive h n).1), serves h,
    Set.mem_iUnion.mpr ⟨0, cone_mono (Set.empty_subset _) hz⟩, ?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hr
  exact exclusion n _ (stages h n).good r hn

/-- The extension and exclusion hypotheses separate the sequence and
perfect subtree principles in a countable Turing ideal. -/
theorem separation_of_step {I : ℕ → Tapes → Prop} (h : Step I)
    (z : RealCode) (hc : Closed (unpack z)) (hp : Positive (unpack z))
    (hz : computes ∅ z)
    (exclusion : ∀ n O, I n O → ∀ r ∈ cone O, ¬ PerfectInside (unpack z) (unpack r)) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J := by
  obtain ⟨J,hJ,hi,hm,mem,hex⟩ := separation_witness_of_step h z hz exclusion
  refine ⟨J,hJ,hi,hm,fun hP => ?_⟩
  obtain ⟨r,hr,hinside⟩ := hP z mem hc hp
  exact hex r hr hinside

end Positive_Trees
