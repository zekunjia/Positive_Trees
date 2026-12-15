module

public import Positive_Trees.DensitySelect
public import Positive_Trees.DensityPerfect
public import Positive_Trees.Comparison

@[expose] public section

namespace Positive_Trees.Density

theorem mem_words (x : Word) (n : Nat) : x ∈ words n ↔ x.length = n := by
  refine ⟨?_, fun he => he ▸ words_complete x⟩
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.mem_append, List.mem_map, List.mem_map]
    rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [ih _ hy]

theorem nodup_words (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨ih.map (by simp [Function.Injective]), ih.map (by simp [Function.Injective]), ?_⟩
    intro x h₁ y h₂ hxy
    subst y
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h₂
    cases hb

theorem count_filter (T : Test) (x : Word) (n : Nat) :
    count T x n = ((words n).filter fun y => T (x ++ y)).length := by
  induction n generalizing x with
  | zero => cases h : T x <;> simp [count, words, h]
  | succ n ih =>
    simp [words, count, List.filter_map, ih, Function.comp_def]

theorem count_eq_width (T : Test) (x : Word) (n : Nat) :
    count T x n = width (fun y => T (x ++ y) = true) n := by
  rw [count_filter, ← card_levelWords, ← List.toFinset_card_of_nodup ((nodup_words n).filter _)]
  congr 1
  ext y
  simp [mem_levelWords, mem_words, and_comm]

theorem positive_iff (T : Test) : Positive T ↔ Positive_Trees.Positive (fun x => T x = true) := by
  simp only [Positive, Positive_Trees.Positive, count_eq_width, List.nil_append]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun n => (ha n).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le)⟩
  · rintro ⟨k, hk⟩
    exact ⟨2^k, hk⟩

theorem isTree_iff (T : Test) : IsTree T ↔ Closed (fun x => T x = true) := by
  constructor
  · rintro h x _ ⟨y, rfl⟩
    exact h x y
  · exact fun h x y => h (s := x) (t := x ++ y) ⟨y, rfl⟩

theorem perfect_iff (T : Test) : Perfect T ↔ Positive_Trees.Perfect (fun x => T x = true) := by
  constructor
  · rintro ⟨ht, hr, hs⟩
    refine ⟨hr, (isTree_iff T).mp ht, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hs x hx
    exact ⟨x ++ y, ⟨y, rfl⟩, hy⟩
  · rintro ⟨hr, ht, hs⟩
    refine ⟨(isTree_iff T).mpr ht, hr, fun x hx => ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hs x hx
    exact ⟨y, hy⟩

theorem coding_instance (H : Stages) :
    Closed (fun x => codingTree H x = true) ∧
    Positive_Trees.Positive (fun x => codingTree H x = true) ∧
    PerfectInside (fun x => codingTree H x = true) (fun x => evenOnes x = true) :=
  ⟨(isTree_iff _).mp (coding_isTree H),
   (positive_iff _).mp (coding_bound H).positive,
   evenOnes_in_coding H, (perfect_iff _).mp evenOnes_perfect⟩

end Positive_Trees.Density
