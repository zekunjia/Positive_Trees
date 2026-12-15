module

public import Positive_Trees.DensityBlocks

@[expose] public section

namespace Positive_Trees.Density

abbrev Stages := Nat → Nat → Bool

def First (H : Stages) (e t : Nat) : Prop :=
  H e t = true ∧ ∀ s < t, H e s ≠ true

theorem First.unique {H : Stages} {e s t : Nat} (hs : First H e s) (ht : First H e t) :
    s = t := by
  rcases Nat.lt_trichotomy s t with h | h | h
  · exact False.elim (ht.2 s h hs.1)
  · exact h
  · exact False.elim (hs.2 t h ht.1)

theorem first_search {H : Stages} {e t L : Nat} :
    (List.range L).find? (H e) = some t ↔ t < L ∧ First H e t := by
  rw [List.find?_eq_some_iff_getElem]
  simp [First]
  exact ⟨fun ⟨h, hl, hm⟩ => ⟨hl, h, hm⟩, fun ⟨hl, h, hm⟩ => ⟨h, hl, hm⟩⟩

theorem exists_first {H : Stages} {e t : Nat} (h : H e t = true) :
    ∃ s, First H e s := by
  cases hf : (List.range (t+1)).find? (H e) with
  | none => exact False.elim (List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega)) h)
  | some s => exact ⟨s, (first_search.mp hf).2⟩

def blocked (H : Stages) (e : Nat) (x : Word) : Bool :=
  match (List.range x.length).find? (H e) with
  | some t => zeros t (e+3) x
  | none => false

theorem blocked_iff {H : Stages} {e : Nat} {x : Word} :
    blocked H e x = true ↔ ∃ t, First H e t ∧ zeros t (e+3) x = true := by
  constructor
  · unfold blocked
    split
    · rename_i t hf
      exact fun hz => ⟨t, (first_search.mp hf).2, hz⟩
    · simp
  · rintro ⟨t, hf, hz⟩
    have hl := zeros_long hz (by omega)
    unfold blocked
    rw [first_search.mpr ⟨by omega, hf⟩]
    exact hz

def survive (H : Stages) (k : Nat) (x : Word) : Bool :=
  !(List.range k).any (fun e => blocked H e x)

def codingTree (H : Stages) (x : Word) : Bool := survive H x.length x

theorem survive_iff {H : Stages} {k : Nat} {x : Word} :
    survive H k x = true ↔ ∀ e < k, blocked H e x ≠ true := by
  simp [survive]

theorem codingTree_iff {H : Stages} {x : Word} :
    codingTree H x = true ↔ ∀ e, blocked H e x ≠ true := by
  rw [codingTree, survive_iff]
  refine ⟨fun h e he => ?_, fun h e _ => h e⟩
  obtain ⟨t, _, hz⟩ := blocked_iff.mp he
  have := zeros_long hz (by omega)
  exact h e (by omega) he

theorem coding_isTree (H : Stages) : IsTree (codingTree H) := by
  intro x y h
  refine codingTree_iff.mpr fun e he => (codingTree_iff.mp h) e ?_
  obtain ⟨t, hf, hz⟩ := blocked_iff.mp he
  exact blocked_iff.mpr ⟨t, hf, zeros_extend hz (zeros_long hz (by omega)) y⟩

theorem count_blocked (H : Stages) (e n : Nat) :
    2^(e+3) * count (blocked H e) [] n ≤ 2^n := by
  by_cases h : ∃ t, First H e t ∧ t + (e+3) ≤ n
  · obtain ⟨t, ht, hl⟩ := h
    have hc := count_cover (blocked H e) (zeros t (e+3)) (fun _ => false) [] n
      (by
        intro x _ hx
        obtain ⟨s, hs, hz⟩ := blocked_iff.mp hx
        rw [First.unique hs ht] at hz
        exact Or.inl hz)
    simp only [count_const, Bool.false_eq_true, ite_false, Nat.add_zero] at hc
    apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    simpa [Nat.add_assoc] using Nat.le_of_eq (count_zeros [] t (e+3) r)
  · have hc := count_cover (blocked H e) (fun _ => false) (fun _ => false) [] n
      (by
        intro x hl hx
        obtain ⟨t, ht, hz⟩ := blocked_iff.mp hx
        have := zeros_long hz (by omega)
        simp only [List.length_nil, Nat.zero_add] at hl
        exact False.elim (h ⟨t, ht, by omega⟩))
    simp [count_const] at hc
    simp [hc]

section UnionBound

variable (P B : Nat → Test)
    (hp : ∀ k x, P k x = true ↔ ∀ e < k, B e x ≠ true)
    (hb : ∀ e n : Nat, 2^(e+3) * count (B e) [] n ≤ 2^n)

include hp in
private theorem union_step (k n : Nat) :
    count (P k) [] n ≤ count (P (k+1)) [] n + count (B k) [] n := by
  apply count_cover
  intro x _ hx
  by_cases h : B k x = true
  · exact Or.inr h
  · left
    refine (hp _ _).mpr fun e he => ?_
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he) with rfl | hl
    · exact h
    · exact ((hp _ _).mp hx) _ hl

include hp hb

theorem geometric_bound (n k : Nat) :
    3 * (2^k * 2^n) + 2^n ≤ 4 * (2^k * count (P k) [] n) := by
  induction k with
  | zero =>
    have h : P 0 = fun _ => true := by funext w; simp [hp]
    simp only [h, count_const, ite_true, Nat.pow_zero, Nat.one_mul]
    omega
  | succ k ih =>
    have h := Nat.mul_le_mul_left (2^k) (union_step P B hp k n)
    rw [Nat.mul_add] at h
    have hb := hb k n
    rw [Nat.pow_add, Nat.mul_right_comm] at hb
    have h8 : (2 : Nat)^3 = 8 := rfl
    rw [h8] at hb
    rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2, Nat.mul_right_comm (2^k) 2]
    omega

def ThreeQuarters (T : Test) : Prop := ∀ n : Nat, 3 * 2^n ≤ 4 * count T [] n

theorem geometric_union : ThreeQuarters (fun x => P x.length x) := by
  intro n
  have h := count_cover (P n) (fun x => P x.length x) (fun _ => false) [] n
    (by
      intro x hl hx
      simp only [List.length_nil, Nat.zero_add] at hl
      exact Or.inl (by rwa [hl]))
  simp only [count_const, Bool.false_eq_true, ite_false, Nat.add_zero] at h
  apply Nat.le_trans _ (Nat.mul_le_mul_left 4 h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  rw [Nat.mul_left_comm (2^n) 3, Nat.mul_left_comm (2^n) 4]
  exact Nat.le_trans (Nat.le_add_right _ _) (geometric_bound P B hp hb n n)

end UnionBound

theorem ThreeQuarters.positive {T : Test} (h : ThreeQuarters T) : Positive T := by
  refine ⟨4, fun n => ?_⟩
  have := h n
  omega

theorem coding_bound (H : Stages) : ThreeQuarters (codingTree H) :=
  geometric_union (survive H) (blocked H) (fun _ _ => survive_iff) (count_blocked H)

end Positive_Trees.Density
