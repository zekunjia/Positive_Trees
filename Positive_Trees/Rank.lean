module

public import Positive_Trees.Paths
public import Positive_Trees.Model
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
namespace Positive_Trees

open List

def cylinder (s : Word) : Set RealCode := {x | seg x s.length = s}

def derived (K : Set RealCode) : Set RealCode :=
  {x | ∀ n, (K ∩ cylinder (seg x n)).Infinite}

def iterDeriv (K : Set RealCode) : ℕ → Set RealCode
  | 0 => K
  | d+1 => derived (iterDeriv K d)

theorem seg_get {x : RealCode} {i n : ℕ} (hi : i < n) :
    (seg x n)[i]'(by simpa using hi) = x i := by simp [seg]

theorem seg_ext {x y : RealCode} {n : ℕ} (h : ∀ i < n, x i = y i) :
    seg x n = seg y n := by
  unfold seg
  exact congrArg List.ofFn (funext fun i => h i.val i.isLt)

theorem seg_eq_iff {x y : RealCode} {n : ℕ} :
    seg x n = seg y n ↔ ∀ i < n, x i = y i := by
  refine ⟨fun e i hi => ?_, seg_ext⟩
  have hp : seg x n <+: seg y n := e ▸ prefix_refl _
  simpa [seg] using hp.getElem (i := i) (by simpa using hi)

@[simp] theorem mem_seg {x y : RealCode} {n : ℕ} :
    y ∈ cylinder (seg x n) ↔ seg y n = seg x n := by
  simp only [cylinder, Set.mem_ofPred_eq, seg_length]

theorem cyl_anti {s t : Word} (h : s <+: t) : cylinder t ⊆ cylinder s := by
  intro x hx
  have e : seg x t.length = t := hx
  have p := seg_mono x h.length_le
  rw [e] at p
  rcases prefix_or_prefix_of_prefix p h with h' | h'
  · exact h'.eq_of_length (seg_length _ _)
  · exact (h'.eq_of_length (seg_length _ _).symm).symm

theorem derived_iff {K : Set RealCode} {x : RealCode} :
    x ∈ derived K ↔ ∀ n, ∃ y ∈ K, seg y n = seg x n ∧ y ≠ x := by
  constructor
  · intro h n
    by_contra! hf
    have sub : K ∩ cylinder (seg x n) ⊆ {x} := fun _ hy =>
      hf _ hy.1 (mem_seg.mp hy.2)
    exact h n ((Set.finite_singleton x).subset sub)
  · intro h n fin
    have bd : ∃ m, ∀ y ∈ K ∩ cylinder (seg x n), seg y m = seg x m → y = x := by
      generalize K ∩ cylinder (seg x n) = A at *
      induction A, fin using Set.Finite.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert y A _ _ ih =>
        obtain ⟨m,hm⟩ := ih
        by_cases hy : y = x
        · subst y
          exact ⟨m,by simpa using hm⟩
        · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
          refine ⟨m+i+1, ?_⟩
          intro z hz he
          rcases hz with rfl | hz
          · exact (hi (seg_eq_iff.mp he i (by omega))).elim
          · exact hm z hz (seg_ext fun j hj => seg_eq_iff.mp he j (by omega))
    obtain ⟨m,hm⟩ := bd
    obtain ⟨y,hy,he,hne⟩ := h (max m n)
    exact hne (hm y ⟨hy,mem_seg.mpr (seg_ext fun j hj => seg_eq_iff.mp he j (by omega))⟩
      (seg_ext fun j hj => seg_eq_iff.mp he j (by omega)))

theorem derived_nonempty {K : Set RealCode} : (derived K).Nonempty ↔ K.Infinite := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    exact (hx 0).mono Set.inter_subset_left
  · intro h
    let R : Tree := fun s => (K ∩ cylinder s).Infinite
    have cl : Closed R := fun {_ _} hp ht => Set.Infinite.mono
      (Set.inter_subset_inter_right K (cyl_anti hp)) ht
    have inf : InfiniteTree R := by
      intro n
      by_contra! he
      have each : ∀ f : Fin n → Bool, (K ∩ cylinder (ofFn f)).Finite := by
        intro f
        by_contra hf
        exact he _ hf (length_ofFn)
      have hu := Set.finite_iUnion each
      exact h (hu.subset fun x hx => Set.mem_iUnion.mpr
        ⟨fun i : Fin n => x i,hx,mem_seg.mpr rfl⟩)
    exact infinite_path cl inf

theorem iter_nonempty_iff {K : Set RealCode} {i : ℕ} :
    (iterDeriv K (i+1)).Nonempty ↔ (iterDeriv K i).Infinite :=
  derived_nonempty

theorem Perfect.through {R : Tree} (hp : Perfect R) {s : Word} (hs : R s) :
    ∃ y, Path R y ∧ y ∈ cylinder s := by
  have step : ∀ t, R t → R (leftStep R t) ∧ t <+: leftStep R t ∧
      t.length < (leftStep R t).length := by
    intro t ht
    obtain ⟨p,l,_⟩ := fork_spec hp ht
    exact ⟨l,prefix_append_of_prefix p,by simpa [leftStep] using Nat.lt_succ_of_le p.length_le⟩
  have q := chain_limit hp.2.1 hs step
  exact ⟨_, q.1, (q.2 0).symm⟩

theorem Perfect.derived_eq {R : Tree} (hp : Perfect R) :
    derived {x | Path R x} = {x | Path R x} := by
  ext x
  rw [derived_iff]
  constructor
  · intro h n
    obtain ⟨y,hy,e,_⟩ := h n
    rw [← e]
    exact hy n
  · intro hx n
    obtain ⟨t,ht,hl,hr⟩ := hp.2.2 _ (hx n)
    obtain ⟨l,pl,el⟩ := hp.through hl
    obtain ⟨r,pr,er⟩ := hp.through hr
    by_cases h : l = x
    · refine ⟨r,pr,mem_seg.mp (cyl_anti (prefix_append_of_prefix ht) er),?_⟩
      intro h'
      subst l r
      change seg x (t ++ [false]).length = _ at el
      change seg x (t ++ [true]).length = _ at er
      simp only [length_append, length_singleton] at el er
      have he := el.symm.trans er
      simp at he
    · exact ⟨l,pl,mem_seg.mp (cyl_anti (prefix_append_of_prefix ht) el),h⟩

theorem Perfect.rank {R : Tree} (hp : Perfect R) (d : ℕ) :
    (iterDeriv {x | Path R x} d).Infinite := by
  apply iter_nonempty_iff.mp
  have fixed (n : ℕ) : iterDeriv {x | Path R x} n = {x | Path R x} := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterDeriv, ih, hp.derived_eq]
  rw [fixed]
  obtain ⟨x,hx,_⟩ := hp.through hp.1
  exact ⟨x,hx⟩

def RankBound (S : Tree) (d : ℕ) (O : Tapes) : Prop :=
  ∀ r ∈ cone O, Closed (unpack r) → (∀ s, unpack r s → S s) →
    (∀ s, unpack r s → ∃ x, Path (unpack r) x ∧ x ∈ cylinder s) →
    (iterDeriv {x | Path (unpack r) x} d).Finite

theorem RankBound.excludes {d : ℕ} {O : Tapes} {S : Tree} (b : RankBound S d O)
    (r : RealCode) (hr : r ∈ cone O) : ¬ PerfectInside S (unpack r) := by
  rintro ⟨sub,hp⟩
  exact hp.rank d (b r hr hp.2.1 sub (fun _ => hp.through))

theorem separation_of_rank {I : ℕ → Tapes → Prop} (h : Step I)
    (z : RealCode) (hc : Closed (unpack z)) (hp : Positive (unpack z))
    (hz : computes ∅ z)
    (rank : ∀ n O, I n O → RankBound (unpack z) n O) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J :=
  separation_of_step h z hc hp hz (fun n O hi => (rank n O hi).excludes)

end Positive_Trees
