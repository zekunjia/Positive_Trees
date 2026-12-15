module

public import Positive_Trees.Rank
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Positive_Trees.Comb

open List

def tree (g : RealCode) : Tree := fun s => ∃ i, row g i ∈ cylinder s

variable {T : Tree} {g y : RealCode} {l : ℕ → ℕ}

theorem closed (g : RealCode) : Closed (tree g) := by
  rintro s t p ⟨i, hi⟩
  exact ⟨i, cyl_anti p hi⟩

theorem row_path (g : RealCode) (i : ℕ) : Path (tree g) (row g i) :=
  fun _ => ⟨i, mem_seg.mpr rfl⟩

theorem pruned {s : Word} (hs : tree g s) : ∃ x, Path (tree g) x ∧ x ∈ cylinder s := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨row g i, row_path g i, hi⟩

variable (h : Scheduled T g y l)
include h

theorem sub {s : Word} (hs : tree g s) : T s := by
  obtain ⟨i, hi⟩ := hs
  exact (show seg (row g i) s.length = s from hi) ▸ h.paths i s.length

theorem agrees {n j : ℕ} (hn : n ≤ l j) : seg (row g j) n = seg y n :=
  seg_ext fun i hi => h.agrees j i (hi.trans_le hn)

theorem grows (n : ℕ) : n ≤ l n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.increasing (Nat.lt_succ_self n)))

theorem spine_path : Path (tree g) y :=
  fun n => ⟨n, mem_seg.mpr (agrees h (grows h n))⟩

theorem finite_test {s : Word} {j : ℕ} (hj : s.length ≤ l j) :
    tree g s ↔ ∃ i ≤ j, seg (row g i) s.length = s := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i ≤ j
    · exact ⟨i, hij, hi⟩
    · refine ⟨j, le_rfl, ?_⟩
      rw [agrees h hj, ← agrees h (hj.trans (h.increasing.monotone (le_of_not_ge hij)))]
      exact hi
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

def test (g : RealCode) (s : Word) : Bool :=
  decide (∃ i ≤ s.length, seg (row g i) s.length = s)

theorem test_iff (s : Word) : test g s = true ↔ tree g s := by
  rw [test, decide_eq_true_eq, ← finite_test h (grows h s.length)]

theorem row_ne_spine (i : ℕ) : row g i ≠ y := by
  obtain ⟨r, _, hr⟩ := h.leaves i
  exact fun e => hr (congrFun e r)

private theorem derivative_aux (S : Set RealCode)
    (rows : Set.range (row g) ⊆ S) (bound : S ⊆ Set.range (row g) ∪ {y}) :
    derived S = {y} := by
  ext x
  constructor
  · intro hx
    change x = y
    by_contra ne
    obtain ⟨r, hr⟩ := Function.ne_iff.mp ne
    have sub' : S ∩ cylinder (seg x (r+1)) ⊆
        Set.range (fun j : Fin (r+1) => row g j) := by
      intro z hz
      have agree : z r = x r := seg_eq_iff.mp (mem_seg.mp hz.2) r (Nat.lt_succ_self _)
      rcases bound hz.1 with ⟨i, rfl⟩ | hy
      · have small : i < r+1 := by
          by_contra! hi
          exact hr (agree.symm.trans (h.agrees i r (hi.trans (grows h i))))
        exact ⟨⟨i, small⟩, rfl⟩
      · exact (hr (agree.symm.trans (congrFun (show z = y from hy) r))).elim
    exact hx (r+1) ((Set.finite_range _).subset sub')
  · rintro rfl
    exact derived_iff.mpr fun n =>
      ⟨row g n, rows ⟨n, rfl⟩, agrees h (grows h n), row_ne_spine h n⟩

theorem derived_rows : derived (Set.range (row g)) = {y} :=
  derivative_aux h _ (fun _ hx => hx) (fun _ hx => Or.inl hx)

theorem path_set : {x | Path (tree g) x} = Set.range (row g) ∪ {y} := by
  ext x
  constructor
  · intro hx
    by_cases hr : x ∈ Set.range (row g)
    · exact Or.inl hr
    · right
      rw [← derived_rows h]
      apply derived_iff.mpr
      intro n
      obtain ⟨i, hi⟩ := hx n
      exact ⟨row g i, ⟨i, rfl⟩, mem_seg.mp hi, fun he => hr ⟨i, he⟩⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact row_path g i
    · exact spine_path h

/-- If the rows agree with `y` on successively longer prefixes and depart before the
next prescribed length, `y` is the unique accumulation point of the path set. -/
theorem unique_accumulation : derived {x | Path (tree g) x} = {y} := by
  rw [path_set h]
  exact derivative_aux h _ (fun _ hx => Or.inl hx) (fun _ hx => hx)

theorem infinite_paths : {x | Path (tree g) x}.Infinite :=
  derived_nonempty.mp (by rw [unique_accumulation h]; exact ⟨y, rfl⟩)

private theorem distinct {i j n : ℕ} (hij : i < j) (hj : l j ≤ n) :
    seg (row g i) n ≠ seg (row g j) n := by
  obtain ⟨r, hr, ne⟩ := h.leaves i
  have hrj := hr.trans_le (h.increasing.monotone hij)
  exact fun e => ne ((seg_eq_iff.mp e r (hrj.trans_le hj)).trans (h.agrees j r hrj))

theorem width_at {n j : ℕ} (hjn : j ≠ 0 → l j ≤ n) :
    j + 1 ≤ width (tree g) n := by
  classical
  let f (i : ℕ) := fun r : Fin n => row g i r
  have inj : Set.InjOn f (↑(Finset.range (j+1)) : Set ℕ) := by
    intro a ha b hb eq
    have he : seg (row g a) n = seg (row g b) n := congrArg List.ofFn eq
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rcases lt_trichotomy a b with lt | rfl | gt
    · exact (distinct h lt ((h.increasing.monotone (show b ≤ j by omega)).trans
        (hjn (by omega))) he).elim
    · rfl
    · exact (distinct h gt ((h.increasing.monotone (show a ≤ j by omega)).trans
        (hjn (by omega))) he.symm).elim
  unfold width
  rw [← Finset.card_range (j+1), ← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, row_path g i n⟩

def lower (l : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => l j ≤ n) n + 1

theorem lower_le (n : ℕ) : lower l n ≤ width (tree g) n :=
  width_at h (Nat.findGreatest_eq_iff.mp rfl).2.1

theorem unbounded (m : ℕ) : ∃ N, ∀ n ≥ N, m < lower l n := by
  refine ⟨l m, fun n hn => ?_⟩
  exact Nat.lt_succ_of_le (Nat.le_findGreatest (P := fun i => l i ≤ n)
    ((grows h m).trans hn) hn)

def schedule (b i : ℕ) := (i + 1) * (i + b)

omit h in
theorem lower_primrec (b : ℕ) : Primrec (lower (schedule b)) := by
  have sch : Primrec (schedule b) :=
    Primrec.nat_mul.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const b))
  have rel : PrimrecRel (fun n j => schedule b j ≤ n) :=
    Primrec.nat_le.comp (sch.comp Primrec.snd) Primrec.fst
  exact Primrec.succ.comp (Primrec.nat_findGreatest Primrec.id rel)

omit h in
/-- For the quadratic sequence of prefix lengths, the level sizes of the tree of row
prefixes have a primitive recursive lower bound tending to infinity. -/
theorem effectively_proper {b : ℕ} (hs : Scheduled T g y (schedule b)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ (∀ m, ∃ N, ∀ n ≥ N, m < f n) ∧
      ∀ n, f n ≤ width (tree g) n :=
  ⟨lower (schedule b), lower_primrec b, unbounded hs, lower_le hs⟩

end Positive_Trees.Comb
