module

public import Positive_Trees.DensityCode

@[expose] public section

namespace Positive_Trees.Density

def evenOnes (x : Word) : Bool :=
  (List.range x.length).all fun i => decide (i % 2 = 0 → x[i]? ≠ some false)

theorem evenOnes_iff (x : Word) :
    evenOnes x = true ↔ ∀ i < x.length, i % 2 = 0 → x[i]? ≠ some false := by
  simp only [evenOnes, List.all_eq_true, List.mem_range, decide_eq_true_eq]

theorem evenOnes_tree : IsTree evenOnes := by
  intro x y h
  refine (evenOnes_iff x).mpr fun i hi he => ?_
  have h' := (evenOnes_iff _).mp h i (by simp; omega) he
  rwa [List.getElem?_append_left hi] at h'

theorem evenOnes_step {x : Word} (hx : evenOnes x = true) (b : Bool)
    (hb : x.length % 2 = 0 → b = true) : evenOnes (x ++ [b]) = true := by
  refine (evenOnes_iff _).mpr fun i hi he => ?_
  by_cases hl : i < x.length
  · rw [List.getElem?_append_left hl]
    exact (evenOnes_iff _).mp hx _ hl he
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have : i = x.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), hb he]
    simp

def Perfect (T : Test) : Prop :=
  IsTree T ∧ T [] = true ∧ ∀ x, T x = true →
    ∃ y : Word, T (x ++ y ++ [false]) = true ∧ T (x ++ y ++ [true]) = true

theorem evenOnes_perfect : Perfect evenOnes := by
  refine ⟨evenOnes_tree, rfl, fun x hx => ?_⟩
  by_cases he : x.length % 2 = 0
  · have h := evenOnes_step hx true (fun _ => rfl)
    exact ⟨[true], evenOnes_step h false (by simp; omega),
      evenOnes_step h true (fun _ => rfl)⟩
  · refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact ⟨evenOnes_step hx false (fun h => False.elim (he h)),
      evenOnes_step hx true (fun _ => rfl)⟩

theorem evenOnes_in_coding (H : Stages) (x : Word) (hx : evenOnes x = true) :
    codingTree H x = true := by
  refine codingTree_iff.mpr fun e he => ?_
  obtain ⟨t, _, hz⟩ := blocked_iff.mp he
  have hl := zeros_long hz (by omega)
  obtain ⟨j, hj, hj'⟩ : ∃ j : Nat, j < e+3 ∧ (t+j) % 2 = 0 := by
    by_cases ht : t % 2 = 0
    · exact ⟨0, by omega, ht⟩
    · exact ⟨1, by omega, by omega⟩
  apply (evenOnes_iff _).mp hx (t+j) (by omega) hj'
  have h := congrArg (fun l : Word => l[j]?) (of_decide_eq_true hz)
  simpa [hj] using h

def Restricted (T : Test) : Prop :=
  IsTree T ∧ ThreeQuarters T ∧ ∀ x, evenOnes x = true → T x = true

theorem coding_restricted (H : Stages) : Restricted (codingTree H) :=
  ⟨coding_isTree H, coding_bound H, evenOnes_in_coding H⟩

end Positive_Trees.Density
