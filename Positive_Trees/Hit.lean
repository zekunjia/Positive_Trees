module

public import Positive_Trees.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace Positive_Trees.Hit

abbrev Group (n : ℕ) := Fin n → Bool

def bits (n : ℕ) (x : RealCode) : Group n := fun i => x i

theorem separate {A : Set RealCode} (h : A.Finite) :
    ∃ N, ∀ n ≥ N, Set.InjOn (bits n) A := by
  classical
  let first (x y : RealCode) := if hxy : x ≠ y then
    Classical.choose (Function.ne_iff.mp hxy) else 0
  let s := h.toFinset
  refine ⟨s.sup (fun x => s.sup (first x)) + 1, ?_⟩
  intro n hn x hx y hy eq
  by_contra ne
  have h₁ : first x y ≤ s.sup (first x) :=
    Finset.le_sup (f := first x) (h.mem_toFinset.mpr hy)
  have h₂ : s.sup (first x) ≤ s.sup (fun z => s.sup (first z)) :=
    Finset.le_sup (f := fun z => s.sup (first z)) (h.mem_toFinset.mpr hx)
  have ht : first x y < n := Nat.lt_of_le_of_lt (h₁.trans h₂) hn
  have he : x (first x y) = y (first x y) := congrFun eq ⟨first x y, ht⟩
  simp only [first, dite_eq_left ne] at he
  exact Classical.choose_spec (Function.ne_iff.mp ne) he

noncomputable def occupied (K H : Set RealCode) (n : ℕ) : Finset (Group n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ x ∈ K, x ∉ H ∧ bits n x = v)

variable {K H : Set RealCode} {t p q n : ℕ}

theorem mem_occupied {v : Group n} :
    v ∈ occupied K H n ↔ ∃ x ∈ K, x ∉ H ∧ bits n x = v := by
  classical
  simp [occupied]

theorem occupied_le (K H : Set RealCode) (n : ℕ) :
    (occupied K H n).card ≤ 2 ^ n := by
  simpa [Group] using Finset.card_le_univ (occupied K H n)

noncomputable def failing (K H : Set RealCode) (n : ℕ) (C : RealCode → Fin t) :
    Finset (Group n → Fin t) := by
  classical
  exact Finset.univ.filter (fun z => ∀ x ∈ K, x ∉ H → z (bits n x) ≠ C x)

theorem mem_failing {C : RealCode → Fin t} {z : Group n → Fin t} :
    z ∈ failing K H n C ↔ ∀ x ∈ K, x ∉ H → z (bits n x) ≠ C x := by
  classical
  simp [failing]

private def avoiding (S : Finset (Group n)) (c : Group n → Fin t) :
    Finset (Group n → Fin t) :=
  Fintype.piFinset (fun v => if v ∈ S then Finset.univ.erase (c v) else Finset.univ)

private theorem mem_avoiding {S : Finset (Group n)} {c z : Group n → Fin t} :
    z ∈ avoiding S c ↔ ∀ v ∈ S, z v ≠ c v := by
  rw [avoiding, Fintype.mem_piFinset]
  apply forall_congr'
  intro v
  by_cases hv : v ∈ S <;> simp [hv]

private theorem card_avoiding (S : Finset (Group n)) (c : Group n → Fin t) :
    (avoiding S c).card = (t - 1) ^ S.card * t ^ (2 ^ n - S.card) := by
  rw [avoiding, Fintype.card_piFinset, ← Finset.prod_mul_prod_compl S]
  apply congrArg₂ Nat.mul
  · apply Finset.prod_eq_pow_card
    intro v hv
    simp [hv, Finset.card_erase_of_mem]
  · have eq : Sᶜ.card = 2 ^ n - S.card := by simp [Finset.card_compl, Group]
    rw [← eq]
    apply Finset.prod_eq_pow_card
    intro v hv
    simp [Finset.mem_compl.mp hv]

theorem card_vectors (n t : ℕ) :
    Fintype.card (Group n → Fin t) = t ^ (2 ^ n) := by
  simp [Group]

theorem failing_le (K H : Set RealCode) (n : ℕ) (C : RealCode → Fin t) :
    (failing K H n C).card ≤
      (t - 1) ^ (occupied K H n).card * t ^ (2 ^ n - (occupied K H n).card) := by
  let c (v : Group n) : Fin t :=
    if hv : v ∈ occupied K H n then C (Classical.choose (mem_occupied.mp hv))
    else C (fun _ => false)
  rw [← card_avoiding _ c]
  apply Finset.card_le_card
  intro z hz
  refine mem_avoiding.mpr fun v hv => ?_
  obtain ⟨hx, hh, he⟩ := Classical.choose_spec (mem_occupied.mp hv)
  have miss := mem_failing.mp hz _ hx hh
  rw [he] at miss
  simpa only [c, dite_eq_left hv] using miss

theorem failing_const (K H : Set RealCode) (n : ℕ) (a : Fin t) :
    (failing K H n (fun _ => a)).card =
      (t - 1) ^ (occupied K H n).card * t ^ (2 ^ n - (occupied K H n).card) := by
  rw [← card_avoiding _ (fun _ => a)]
  congr 1
  ext z
  rw [mem_failing, mem_avoiding]
  constructor
  · intro hz v hv
    obtain ⟨x, hx, hh, rfl⟩ := mem_occupied.mp hv
    exact hz x hx hh
  · intro hz x hx hh
    exact hz _ (mem_occupied.mpr ⟨x, hx, hh, rfl⟩)

def W0 (K H : Set RealCode) (t p q n : ℕ) : Prop :=
  ∀ C : RealCode → Fin t, q * (failing K H n C).card < p * t ^ (2 ^ n)

private theorem cancel_unoccupied (ht : 0 < t) {r : ℕ} (hr : r ≤ 2 ^ n) :
    q * ((t - 1) ^ r * t ^ (2 ^ n - r)) < p * t ^ (2 ^ n) ↔
    q * (t - 1) ^ r < p * t ^ r := by
  have eq : t ^ (2 ^ n) = t ^ r * t ^ (2 ^ n - r) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hr]
  rw [eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact ⟨Nat.lt_of_mul_lt_mul_right, fun h => Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos ht)⟩

theorem restricted_iff (ht : 0 < t) (admissible : (RealCode → Fin t) → Prop)
    (constant : ∃ a, admissible (fun _ => a)) :
    (∀ C, admissible C → q * (failing K H n C).card < p * t ^ (2 ^ n)) ↔
    q * (t - 1) ^ (occupied K H n).card < p * t ^ (occupied K H n).card := by
  rw [← cancel_unoccupied ht (occupied_le K H n)]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := constant
    rw [← failing_const K H n a]
    exact h _ ha
  · intro h C _
    exact (Nat.mul_le_mul_left q (failing_le K H n C)).trans_lt h

theorem w0_iff (ht : 0 < t) :
    W0 K H t p q n ↔
    q * (t - 1) ^ (occupied K H n).card < p * t ^ (occupied K H n).card := by
  simpa only [W0, forall_const] using
    (restricted_iff (K := K) (H := H) (n := n) (p := p) (q := q)
      ht (fun _ => True) ⟨⟨0, ht⟩, trivial⟩)

end Positive_Trees.Hit
