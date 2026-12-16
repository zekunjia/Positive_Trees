module

public import Positive_Trees.JointRows
public import Positive_Trees.JointSaturation
public import Positive_Trees.JointProgress

@[expose] public section

namespace Positive_Trees

open Encodable Fair MeasureTheory Nat.Partrec Nat.Partrec.Code Sharp DegreeCoding

namespace Joint

private theorem two_le (r : ℕ) : 2 ≤ 2^(r+1) := by
  have h : 1 ≤ 2^r := Nat.one_le_two_pow
  rw [pow_succ]
  omega

private theorem other_point {T : Tree} {x : RealCode} {n : ℕ}
    (h : supported T (seg x n)) (z : RealCode) :
    ∃ y, Path T y ∧ seg y n = seg x n ∧ y ≠ z := by
  by_contra! hn
  have hs : {y | Path T y} ∩ cylinder (seg x n) ⊆ {z} :=
    fun y hy => hn y hy.1 (mem_seg.mp hy.2)
  have hz : μ.real ({z} : Set RealCode) = 0 := by simp [Measure.real]
  exact h.not_ge ((measureReal_mono hs).trans_eq hz)

private theorem stable {a : Code} {r i N : ℕ} {b : RealCode}
    (hc : coded a i) (hb : ∀ m ≥ N, b m = false) :
    saturated (2^(r+1)) (rowTree a r i b) := by
  apply saturated_of_full (two_le _) ((row_mass a r i b).2.mpr hc) (n := r+2+N)
  intro x hx
  apply row_path.mpr
  constructor
  · apply outside
    intro hr
    obtain ⟨y, hy, he, hn⟩ := other_point hx zeros
    have hr' := cyl_anti (seg_mono x (Nat.le_add_right (r+2) N)) (mem_seg.mpr he)
    exact hn ((covered hc (row_path.mp hy).1).resolve_left fun h =>
      h (mem_seg.mpr ((mem_seg.mp hr').trans (mem_seg.mp hr))))
  · intro ho
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ho
    obtain ⟨y, hy, he, hn⟩ := other_point hx (spine r false)
    apply (row_path.mp hy).2
    by_cases h : m < N
    · refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      have hh := cyl_anti (seg_mono x (show r+2+m+1 ≤ r+2+N by omega)) (mem_seg.mpr he)
      exact mem_seg.mpr ((mem_seg.mp hh).trans (mem_seg.mp hm))
    · have hi := slot_init hm (show r+2+N ≤ r+2+m by omega)
      rw [hb m (by omega)] at hi
      obtain ⟨k, hk, hy'⟩ := first_slot (Nat.le_add_right _ _) (he.trans hi) hn
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rwa [hb k (by omega)]

private theorem unstable {a : Code} {r i : ℕ} {b : RealCode} (he : ∀ n, b (2*n) = false)
    (hb : ∀ n, ∃ m ≥ n, b m = true) : ¬saturated (2^(r+1)) (rowTree a r i b) := by
  rintro ⟨n, hn⟩
  obtain ⟨m, hm, ht⟩ := hb n
  have hw : supported (rowTree a r i b) (seg (spine r false) n) := by
    have sub : cylinder (slot r false m) ⊆
        {x | Path (rowTree a r i b) x} ∩ cylinder (seg (spine r false) n) :=
      fun _ hx => ⟨retained (show false ≠ b m by simp [ht]) hx,
        mem_seg.mpr (slot_init hx (by omega))⟩
    exact (cylinder_pos _).trans_le (measureReal_mono sub)
  have hall := full_of_saturated (two_le _) (row_mass a r i b).1 hn (seg_length _ _) hw
  let x := point r false (2*n)
  have hi : seg x n = seg (spine r false) n :=
    slot_init (point_mem _ _ _) (by omega)
  have hx : Path (rowTree a r i b) x := by
    intro k
    apply row_closed a r i b (seg_mono x (Nat.le_add_right k n))
    apply hall
    rw [← hi]
    exact seg_mono x (Nat.le_add_left _ _)
  apply (row_path.mp hx).2
  exact Set.mem_iUnion.mpr ⟨2*n, by rw [he]; exact point_mem _ _ _⟩

end Joint

open Joint in
/-- Prescribe exact measure by a Π⁰₂ set and saturation by its difference with another. -/
theorem code_joint_rows (r : ℕ) {P B : RealCode} (hp : IsPi02 P) (hb : IsPi02 B) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / ((2^(r+1) : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / ((2^(r+1) : ℕ) : ℝ) ↔
        P j = true) ∧
      (∀ j, saturated (2^(r+1)) (unpack (c j)) ↔ P j = true ∧ B j ≠ true) := by
  classical
  obtain ⟨b, hpr, heven, hstep⟩ := joint_progress hb
  obtain ⟨a, he⟩ := pi02_eval hp
  have hp' (i) : coded a i ↔ P i = true := (he i).symm
  let c (i k : ℕ) := decide (rowTree a r i (b i) (Search.word k))
  have hc : Computable₂ c :=
    ((row_prim a r hpr).comp .fst (Search.pr_word.comp .snd)).decide.to_comp
  have eq (i) : unpack (c i) = rowTree a r i (b i) := by
    funext w
    simp [unpack, c]
  refine ⟨c, hc, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [eq]
    exact row_closed _ _ _ _
  · rw [eq]
    exact (row_mass _ _ _ _).1
  · rw [eq, (row_mass _ _ _ _).2, hp']
  · rw [eq, ← hp', Ne, hstep]
    constructor
    · intro hs
      have hm := row_mass a r j (b j)
      exact ⟨hm.2.mp (measure_of_saturated (two_le _) hm.1 hs), fun ho =>
        unstable (heven j) ho hs⟩
    · rintro ⟨hP, hn⟩
      push Not at hn
      obtain ⟨N, hN⟩ := hn
      exact stable hP (N := N) fun m hm => Bool.eq_false_iff.mpr (hN m hm)

end Positive_Trees
