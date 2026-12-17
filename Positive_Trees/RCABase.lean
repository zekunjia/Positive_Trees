module

public import Positive_Trees.RCARules

@[expose] public section

namespace Positive_Trees.RCA

section
variable {M : Type} [Model M]

attribute [simp] E_zero p₁_pair p₂_pair pair_p get_put

theorem E_pos (x : M) : 0 < E x := lt_of_le_of_lt zero_le (lt_E x)

@[simp] theorem E_one : E (1 : M) = 2 := by
  simpa using E_succ (0 : M)

@[simp] theorem ht_one : ht (1 : M) = 0 :=
  (ht_iff zero_lt_one).mpr (by simp)

theorem ht_left {x : M} (hx : 0 < x) : ht (2*x) = ht x+1 := by
  obtain ⟨h,l⟩ := (ht_iff hx).mp rfl
  refine (ht_iff (mul_pos zero_lt_two hx)).mpr ⟨?_,?_⟩
  · rw [E_succ]; exact mul_le_mul_of_nonneg_left h zero_le
  · rw [E_succ (ht x+1)]; exact mul_lt_mul_of_pos_left l zero_lt_two

theorem ht_right {x : M} (hx : 0 < x) : ht (2*x+1) = ht x+1 := by
  obtain ⟨h,l⟩ := (ht_iff hx).mp rfl
  refine (ht_iff (lt_of_le_of_lt zero_le (lt_succ.mpr le_rfl))).mpr ⟨?_,?_⟩
  · rw [E_succ]
    exact (mul_le_mul_of_nonneg_left h zero_le).trans le_self_add
  · rw [E_succ (ht x+1)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (succ_le.mpr l) zero_le)
    rw [mul_add, mul_one]
    exact add_lt_add_right one_lt_two _


theorem child_cases {y : M} (hy : 1<y) : ∃ x : M, 0<x ∧ (y=2*x ∨ y=2*x+1) := by
  let x := y/2
  have h : 2*x ≤ y := by rw [mul_comm]; exact (le_div_iff_mul_le zero_lt_two).mp le_rfl
  have l : y < (2*x+1)+1 := by
    have t : y < (x+1)*2 := (div_le_iff_lt_mul zero_lt_two).mp le_rfl
    rwa [mul_comm, mul_add, mul_one, ← one_add_one_eq_two (R := M), ← add_assoc,
      one_add_one_eq_two] at t
  have e : y=2*x ∨ y=2*x+1 := by
    rcases h.eq_or_lt with he|he
    · exact Or.inl he.symm
    exact Or.inr (le_antisymm (lt_succ.mp l) (succ_le.mpr he))
  refine ⟨x,?_,e⟩
  by_contra! hn
  rw [le_antisymm hn zero_le] at e
  rcases e with e|e <;> simp [e] at hy

theorem tab {f : M → M} (hf : F f) (n : M) : ∃ c : M, ∀ i < n, get c i = f i := by
  obtain ⟨u,hu,_,hs⟩ := recF (f := fun _ => 0) (g := fun _ i c => put c i (f i))
    (by internal) (by internal)
  suffices ∀ i < n, get (u 0 n) i = f i from ⟨_,this⟩
  refine ind (P := fun j => ∀ i < j, get (u 0 j) i = f i) (by internal) (by simp) ?_ n
  intro j h i hi
  rw [hs]
  rcases (lt_succ.mp hi).eq_or_lt with rfl|hl
  · simp
  rw [get_put_ne _ _ _ hl.ne]
  exact h i hl

end

variable {M : Type} [Arithmetic M]

def Tree (T : M → Prop) : Prop := (∀ x, T x → 0<x) ∧ ∀ x, T (2*x) ∨ T (2*x+1) → 0<x → T x
def Infinite (T : M → Prop) : Prop := ∀ n, ∃ x, T x ∧ ht x = n
def Path (T : M → Prop) (f : M → M) : Prop := f 0 = 1 ∧ (∀ n, T (f n)) ∧
  ∀ n, f (n+1) = 2*f n ∨ f (n+1) = 2*f n+1
def Desc (x y : M) : Prop := ∃ j ≤ y, x*E j ≤ y ∧ y < (x+1)*E j
def Perfect (T : M → Prop) : Prop := Tree T ∧ T 1 ∧
  (∀ x, T x → T (2*x) ∨ T (2*x+1)) ∧
  ∀ x, T x → ∃ y, Desc x y ∧ T (2*y) ∧ T (2*y+1)
def Table (T : M → Prop) (g : M → M → M) : Prop :=
  (∀ i, Path T (g i)) ∧ ∀ i j, i < j → ∃ n, g i n ≠ g j n
def WKL (M : Type) [Model M] : Prop :=
  ∀ T : M → Prop, D T → Tree T → Infinite T → ∃ f, F f ∧ Path T f
def grid (k n : M) : M := k + 2*n + 2
def cap (a b k n : M) : M := E (grid k n - ceil a b n)
def Bound (T : M → Prop) (a b k : M) : Prop :=
  ∀ H c, (∀ x, T x → ht x ≤ H →
    E (grid k H - ceil a b (ht x)) ≤ get c x ∨
    (ht x < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x)) →
    E (grid k H - k) ≤ get c 1
def DimPos (T : M → Prop) : Prop := ∃ a b k, 1 ≤ a ∧ a ≤ b ∧ Bound T a b k
def One (M : Type) [Model M] : Prop :=
  ∀ T : M → Prop, D T → Tree T → DimPos T → ∃ f, F f ∧ Path T f
def TrialAt (T : M → Prop) (a b k u H : M) (m : M → M) : Prop :=
  m 1 = u ∧ (∀ x, 0<x → ht x ≤ H → (¬T x → m x = 0) ∧ m x ≤ cap a b k (ht x)) ∧
  ∀ x, 0<x → ht x < H → m (2*x) + m (2*x+1) = 4*m x

def Trial (T : M → Prop) (a b k H : M) (m : M → M) : Prop := TrialAt T a b k 2 H m

end Positive_Trees.RCA
