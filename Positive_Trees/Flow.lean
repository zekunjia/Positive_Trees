module

public import Positive_Trees.FlowDefs
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Nat.Find

@[expose] public section

open List

namespace Positive_Trees.Flow

variable {T : List Bool → Prop} {a b k N : ℕ}

theorem exponent_le (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) : exponent a b n ≤ n := by
  apply (Nat.div_le_iff_le_mul (show 0 < b by omega)).2
  have h := Nat.mul_le_mul_right n hab
  rw [Nat.mul_comm n b]
  omega

def cap (a b k : ℕ) (σ : List Bool) : ℕ := weight a b (grid k σ.length) σ

private theorem scale (ha : 1 ≤ a) (hab : a ≤ b) (σ : List Bool) (h : ℕ)
    (hn : σ.length + h = N) :
    weight a b (grid k N) σ = cap a b k σ * 4 ^ h := by
  have he := exponent_le ha hab σ.length
  unfold cap weight
  rw [show grid k N - exponent a b σ.length =
      grid k σ.length - exponent a b σ.length + 2 * h by unfold grid; omega,
    Nat.pow_add, Nat.pow_mul]

private theorem exclusive {σ τ : List Bool} (h₀ : σ ++ [false] <+: τ)
    (h₁ : σ ++ [true] <+: τ) : False := by
  have h := prefix_of_prefix_length_le h₀ h₁ (by simp)
  simp at h

private def LocalCut (T : List Bool → Prop) (N : ℕ) (σ : List Bool)
    (C : List (List Bool)) : Prop :=
  C.Pairwise (fun x y => ¬ x <+: y ∧ ¬ y <+: x) ∧
  (∀ x ∈ C, σ <+: x ∧ T x ∧ x.length ≤ N) ∧
  (∀ τ : List Bool, σ <+: τ → T τ → τ.length = N → ∃ x ∈ C, x <+: τ)

private theorem join {σ : List Bool} {A B : List (List Bool)} (hn : σ.length < N)
    (hA : LocalCut T N (σ ++ [false]) A) (hB : LocalCut T N (σ ++ [true]) B) :
    LocalCut T N σ (A ++ B) := by
  refine ⟨pairwise_append.mpr ⟨hA.1, hB.1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    have u := (hA.2.1 x hx).1
    have v := (hB.2.1 y hy).1
    exact ⟨fun h => exclusive (u.trans h) v, fun h => exclusive u (v.trans h)⟩
  · intro x hx
    rcases mem_append.mp hx with hx | hx
    · obtain ⟨hp, h⟩ := hA.2.1 x hx
      exact ⟨(prefix_append _ _).trans hp, h⟩
    · obtain ⟨hp, h⟩ := hB.2.1 x hx
      exact ⟨(prefix_append _ _).trans hp, h⟩
  · rintro τ ⟨s, rfl⟩ ht hlen
    match s with
    | [] => simp at hlen; omega
    | false :: u =>
      obtain ⟨x, hx, hp⟩ := hA.2.2 _ ⟨u, by simp⟩ ht hlen
      exact ⟨x, mem_append.mpr (.inl hx), hp⟩
    | true :: u =>
      obtain ⟨x, hx, hp⟩ := hB.2.2 _ ⟨u, by simp⟩ ht hlen
      exact ⟨x, mem_append.mpr (.inr hx), hp⟩

section Rounding

variable [DecidablePred T]

def rounded (T : List Bool → Prop) [DecidablePred T] (a b k : ℕ) : ℕ → List Bool → ℕ
  | 0, σ => if T σ then cap a b k σ else 0
  | h + 1, σ => if T σ then min (cap a b k σ)
      ((rounded T a b k h (σ ++ [false]) + rounded T a b k h (σ ++ [true])) / 4)
    else 0

private theorem merge_cost {x y f g : ℕ} (h : ℕ)
    (hx : x ≤ (f + 2) * 4 ^ h) (hy : y ≤ (g + 2) * 4 ^ h) :
    x + y ≤ ((f + g) / 4 + 2) * 4 ^ (h + 1) := by
  apply Nat.le_trans (Nat.add_le_add hx hy)
  rw [← Nat.add_mul, Nat.pow_succ, Nat.mul_comm (4 ^ h), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem certificate (ht : ∀ {σ τ}, σ <+: τ → T τ → T σ)
    (ha : 1 ≤ a) (hab : a ≤ b) (k h : ℕ) (σ : List Bool) (hn : σ.length + h = N) :
    ∃ C, LocalCut T N σ C ∧
      (C.map (weight a b (grid k N))).sum ≤ (rounded T a b k h σ + 2) * 4 ^ h := by
  induction h generalizing σ with
  | zero =>
    by_cases hσ : T σ
    · refine ⟨[σ], ⟨by simp, ?_, fun _ hp _ _ => ⟨σ, by simp, hp⟩⟩, ?_⟩
      · simp [hσ, show σ.length ≤ N by omega]
      · simp [scale ha hab σ 0 hn, rounded, hσ]
    · refine ⟨[], ⟨by simp, by simp, ?_⟩, by simp⟩
      intro τ hp hτ
      exact (hσ (ht hp hτ)).elim
  | succ h ih =>
    by_cases hσ : T σ
    case neg =>
      refine ⟨[], ⟨by simp, by simp, ?_⟩, by simp⟩
      intro τ hp hτ
      exact (hσ (ht hp hτ)).elim
    by_cases hcap : cap a b k σ ≤ rounded T a b k (h + 1) σ
    case pos =>
      refine ⟨[σ], ⟨by simp, ?_, fun _ hp _ _ => ⟨σ, by simp, hp⟩⟩, ?_⟩
      · simp [hσ, show σ.length ≤ N by omega]
      · simp only [map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero]
        rw [scale ha hab σ _ hn]
        exact Nat.mul_le_mul_right _ (by omega)
    have hr : rounded T a b k (h + 1) σ =
        (rounded T a b k h (σ ++ [false]) + rounded T a b k h (σ ++ [true])) / 4 := by
      simp only [rounded, hσ, ↓reduceIte] at hcap ⊢
      omega
    obtain ⟨A, hA, hA'⟩ := ih (σ ++ [false]) (by simp; omega)
    obtain ⟨B, hB, hB'⟩ := ih (σ ++ [true]) (by simp; omega)
    refine ⟨A ++ B, join (by omega) hA hB, ?_⟩
    rw [map_append, sum_append, hr]
    exact merge_cost h hA' hB'

private theorem root_lower (ht : ∀ {σ τ}, σ <+: τ → T τ → T σ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) (N : ℕ) :
    8 ≤ rounded T a b k N [] := by
  obtain ⟨C, hC, hc⟩ := certificate (N := N) ht ha hab k N [] (by simp)
  have h := Nat.le_trans (hb N C ⟨hC.1, fun x hx => (hC.2.1 x hx).2,
    fun τ => hC.2.2 τ nil_prefix⟩) hc
  rw [show grid k N - k = 4 + 2 * N by unfold grid; omega, Nat.pow_add,
    Nat.pow_mul] at h
  have h' := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))
  omega

private theorem rounded_cap (h : ℕ) (σ : List Bool) :
    rounded T a b k h σ ≤ cap a b k σ ∧ (¬ T σ → rounded T a b k h σ = 0) := by
  cases h <;> by_cases hσ : T σ <;> simp [rounded, hσ]

private theorem rounded_children (h : ℕ) (σ : List Bool) :
    4 * rounded T a b k (h + 1) σ ≤
    rounded T a b k h (σ ++ [false]) + rounded T a b k h (σ ++ [true]) := by
  rw [rounded]
  split <;> omega

end Rounding

def distribute (r : List Bool → ℕ) (σ : List Bool) : ℕ :=
  σ.reverseRecOn (motive := fun _ => ℕ) 8 fun τ bit m =>
    let left := min (r (τ ++ [false])) (4 * m)
    if bit then 4 * m - left else left

private theorem distribute_eq (r : List Bool → ℕ) (σ : List Bool) :
    distribute r (σ ++ [false]) = min (r (σ ++ [false])) (4 * distribute r σ) ∧
    distribute r (σ ++ [true]) = 4 * distribute r σ - distribute r (σ ++ [false]) := by
  simp [distribute]

theorem distribute_law (r : List Bool → ℕ) (σ : List Bool) :
    distribute r (σ ++ [false]) + distribute r (σ ++ [true]) = 4 * distribute r σ := by
  obtain ⟨hl, hr⟩ := distribute_eq r σ
  omega

private theorem distribute_le (r : List Bool → ℕ) (hroot : 8 ≤ r [])
    (hstep : ∀ σ : List Bool, σ.length < N →
        4 * r σ ≤ r (σ ++ [false]) + r (σ ++ [true]))
    (σ : List Bool) (hn : σ.length ≤ N) : distribute r σ ≤ r σ := by
  induction σ using List.reverseRecOn with
  | nil => simpa [distribute, reverseRecOn_nil] using hroot
  | append_singleton τ bit ih =>
    simp only [length_append, length_singleton] at hn
    have h := hstep τ (by omega)
    have h' := ih (by omega)
    obtain ⟨hl, hr⟩ := distribute_eq r τ
    cases bit <;> omega

theorem finite_flow (ht : ∀ {σ τ}, σ <+: τ → T τ → T σ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) (N : ℕ) :
    ∃ m : List Bool → ℕ, m [] = 8 ∧
      (∀ σ : List Bool, σ.length ≤ N →
        (¬ T σ → m σ = 0) ∧ m σ ≤ 2 ^ (grid k σ.length - exponent a b σ.length)) ∧
      (∀ σ : List Bool, σ.length < N →
        m (σ ++ [false]) + m (σ ++ [true]) = 4 * m σ) := by
  classical
  let r (σ : List Bool) := rounded T a b k (N - σ.length) σ
  have hroot : 8 ≤ r [] := by simpa [r] using root_lower ht ha hab hb N
  have hstep : ∀ σ : List Bool, σ.length < N →
      4 * r σ ≤ r (σ ++ [false]) + r (σ ++ [true]) := by
    intro σ hn
    simp only [r, length_append, length_singleton]
    rw [show N - σ.length = N - (σ.length + 1) + 1 by omega]
    exact rounded_children _ _
  refine ⟨distribute r, by simp [distribute], ?_,
    fun σ _ => distribute_law r σ⟩
  intro σ hn
  have h := distribute_le r hroot hstep σ hn
  have hr : r σ ≤ cap a b k σ ∧ (¬ T σ → r σ = 0) := rounded_cap _ _
  exact ⟨fun hx => by have := hr.2 hx; omega, Nat.le_trans h hr.1⟩

structure IsFlow (T : List Bool → Prop) (a b k : ℕ) (m : List Bool → ℕ) : Prop where
  root : m [] = 8
  zero : ∀ σ, ¬ T σ → m σ = 0
  bound : ∀ σ, m σ ≤ cap a b k σ
  law : ∀ σ, m (σ ++ [false]) + m (σ ++ [true]) = 4 * m σ

private theorem decreases [DecidablePred T] {i j : ℕ} (h : i ≤ j) (σ : List Bool) :
    rounded T a b k j σ ≤ rounded T a b k i σ := by
  induction i generalizing σ j with
  | zero =>
    rw [rounded]
    by_cases hσ : T σ
    · simpa [hσ] using (rounded_cap (T := T) (a := a) (b := b) (k := k) j σ).1
    · simp [hσ, (rounded_cap (T := T) (a := a) (b := b) (k := k) j σ).2 hσ]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hl := ih (j := j) (by omega) (σ ++ [false])
      have hr := ih (j := j) (by omega) (σ ++ [true])
      simp only [rounded]
      split <;> omega

theorem infinite_flow (ht : ∀ {σ τ}, σ <+: τ → T τ → T σ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) :
    ∃ m, IsFlow T a b k m := by
  classical
  let f := rounded T a b k
  have ex (σ : List Bool) : ∃ z, ∃ n, f n σ = z := ⟨_, 0, rfl⟩
  let r (σ : List Bool) := Nat.find (ex σ)
  have attain (σ) : ∃ n, f n σ = r σ := Nat.find_spec (ex σ)
  have lower (σ n) : r σ ≤ f n σ := Nat.find_min' (ex σ) ⟨n, rfl⟩
  have hroot : 8 ≤ r [] := by
    obtain ⟨n, hn⟩ := attain []
    rw [← hn]
    exact root_lower ht ha hab hb n
  have hstep (σ) : 4 * r σ ≤ r (σ ++ [false]) + r (σ ++ [true]) := by
    obtain ⟨i, hi⟩ := attain (σ ++ [false])
    obtain ⟨j, hj⟩ := attain (σ ++ [true])
    rw [← hi, ← hj]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (lower σ (i + j + 1)))
      (Nat.le_trans (rounded_children (i + j) σ)
        (Nat.add_le_add (decreases (by omega) _) (decreases (by omega) _)))
  have upper (σ : List Bool) : distribute r σ ≤ f 0 σ :=
    Nat.le_trans (distribute_le (N := σ.length) r hroot (fun τ _ => hstep τ) σ (by omega))
      (lower σ 0)
  refine ⟨distribute r, by simp [distribute], ?_, ?_, distribute_law r⟩
  · intro σ hσ
    exact Nat.eq_zero_of_le_zero (by simpa [f, rounded, hσ] using upper σ)
  · exact fun σ => Nat.le_trans (upper σ) (rounded_cap _ _).1

variable {m : List Bool → ℕ}

def support (m : List Bool → ℕ) (σ : List Bool) : Prop := 0 < m σ

theorem IsFlow.closed (hm : IsFlow T a b k m) {σ τ : List Bool}
    (h : σ <+: τ) (hp : support m τ) : support m σ := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton s bit ih =>
    apply ih
    rw [← append_assoc] at hp
    have := hm.law (σ ++ s)
    unfold support at *
    cases bit <;> omega

private theorem concentrate (hm : IsFlow T a b k m) (σ : List Bool)
    (hs : ∀ τ, σ <+: τ → 0 < m (τ ++ [false]) → ¬ 0 < m (τ ++ [true])) (h : ℕ) :
    ∃ τ, σ <+: τ ∧ τ.length = σ.length + h ∧ m τ = 4 ^ h * m σ := by
  induction h with
  | zero => exact ⟨σ, by simp⟩
  | succ h ih =>
    obtain ⟨τ, hp, hl, he⟩ := ih
    have law := hm.law τ
    have hbit : ∃ bit : Bool, m (τ ++ [bit]) = 4 * m τ := by
      by_cases hx : 0 < m (τ ++ [false])
      · have := hs τ hp hx
        exact ⟨false, by omega⟩
      · exact ⟨true, by omega⟩
    obtain ⟨bit, hb⟩ := hbit
    refine ⟨τ ++ [bit], hp.trans (prefix_append _ _), by simp [hl, Nat.add_assoc], ?_⟩
    rw [hb, he, Nat.pow_succ, Nat.mul_comm (4 ^ h) 4, Nat.mul_assoc]

theorem IsFlow.splits (hm : IsFlow T a b k m) (ha : 1 ≤ a) (hab : a ≤ b)
    (σ : List Bool) (hp : support m σ) :
    ∃ τ, σ <+: τ ∧ support m (τ ++ [false]) ∧ support m (τ ++ [true]) := by
  apply Classical.byContradiction
  intro h
  let d := (grid k σ.length + 1) * b
  obtain ⟨τ, _, hl, he⟩ := concentrate hm σ
    (fun τ p x y => h ⟨τ, p, x, y⟩) d
  have hmin : grid k σ.length + 1 ≤ exponent a b τ.length := by
    apply (Nat.le_div_iff_mul_le (show 0 < b by omega)).2
    have hx := Nat.mul_le_mul_right τ.length ha
    rw [Nat.one_mul] at hx
    change d ≤ _
    omega
  have hmax := exponent_le ha hab τ.length
  have hlt : cap a b k τ < 4 ^ d := by
    unfold cap weight
    change 2 ^ _ < (2 ^ 2) ^ d
    rw [← Nat.pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold grid at *
    omega
  have lo : 4 ^ d ≤ m τ := by
    rw [he]
    simpa using Nat.mul_le_mul_left (4 ^ d) (show 1 ≤ m σ from hp)
  have := hm.bound τ
  omega

private def costBelow (w : List Bool → ℕ) (σ : List Bool) (C : List (List Bool)) : ℕ :=
  (C.map fun x => if σ <+: x then w x else 0).sum

private theorem cost_self (w : List Bool → ℕ) {σ : List Bool} {C : List (List Bool)}
    (hs : σ ∈ C) : w σ ≤ costBelow w σ C := by
  induction C with
  | nil => simp at hs
  | cons x C ih =>
    simp only [costBelow, map_cons, sum_cons] at *
    rcases mem_cons.mp hs with rfl | hx
    · simp
    · have := ih hx
      omega

private theorem cost_children (w : List Bool → ℕ) (σ : List Bool) (C : List (List Bool)) :
    costBelow w (σ ++ [false]) C + costBelow w (σ ++ [true]) C ≤ costBelow w σ C := by
  induction C with
  | nil => simp [costBelow]
  | cons x C ih =>
    simp only [costBelow, map_cons, sum_cons] at *
    by_cases hl : σ ++ [false] <+: x
    · have hr : ¬ σ ++ [true] <+: x := exclusive hl
      have hp : σ <+: x := (prefix_append _ _).trans hl
      simp only [hl, hr, hp, ↓reduceIte]
      omega
    · by_cases hr : σ ++ [true] <+: x
      · have hp : σ <+: x := (prefix_append _ _).trans hr
        simp only [hl, hr, hp, ↓reduceIte]
        omega
      · simp only [hl, hr, ↓reduceIte]
        omega

private theorem support_cost (hm : IsFlow T a b k m) (ha : 1 ≤ a) (hab : a ≤ b)
    (C : List (List Bool)) (σ : List Bool) (h : ℕ) (hn : σ.length + h = N)
    (hc : ∀ τ : List Bool, σ <+: τ → 0 < m τ → τ.length = N →
      ∃ x ∈ C, σ <+: x ∧ x <+: τ) :
    m σ * 4 ^ h * 2 ≤ costBelow (weight a b (grid (k+1) N)) σ C := by
  have hit (τ : List Bool) (d : ℕ) (hd : τ.length + d = N) (ht : τ ∈ C) :
      m τ * 4 ^ d * 2 ≤ costBelow (weight a b (grid (k+1) N)) τ C := by
    apply Nat.le_trans _ (cost_self _ ht)
    have he := exponent_le ha hab τ.length
    have hw : weight a b (grid (k+1) N) τ = weight a b (grid k N) τ * 2 := by
      unfold weight
      rw [show grid (k+1) N - exponent a b τ.length =
        grid k N - exponent a b τ.length + 1 by unfold grid; omega, Nat.pow_succ]
    rw [hw, scale ha hab τ d hd]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hm.bound τ))
  induction h generalizing σ with
  | zero =>
    by_cases hσ : 0 < m σ
    · obtain ⟨x, hx, p, q⟩ := hc σ (by simp) hσ (by omega)
      exact hit σ 0 hn ((p.eq_of_length_le q.length_le).symm ▸ hx)
    · simp [show m σ = 0 by omega]
  | succ h ih =>
    by_cases hσ : σ ∈ C
    · exact hit σ (h+1) hn hσ
    have child (bit : Bool) : m (σ ++ [bit]) * 4 ^ h * 2 ≤
        costBelow (weight a b (grid (k+1) N)) (σ ++ [bit]) C := by
      apply ih _ (by simp; omega)
      intro τ hp hτ hl
      obtain ⟨x, hx, p, q⟩ := hc τ ((prefix_append _ _).trans hp) hτ hl
      have hlt : σ.length < x.length := by
        by_contra he
        exact hσ ((p.eq_of_length_le (by omega)).symm ▸ hx)
      exact ⟨x, hx, prefix_of_prefix_length_le hp q (by simp; omega), q⟩
    apply Nat.le_trans _ (cost_children _ σ C)
    apply Nat.le_trans _ (Nat.add_le_add (child false) (child true))
    rw [← Nat.add_mul, ← Nat.add_mul, hm.law, Nat.pow_succ, Nat.mul_comm 4 (m σ),
      Nat.mul_assoc (m σ) 4, Nat.mul_comm 4 (4 ^ h)]

theorem IsFlow.support_bound (hm : IsFlow T a b k m) (ha : 1 ≤ a) (hab : a ≤ b) :
    Bound (support m) a b (k + 1) := by
  intro N C hC
  have h := support_cost (N := N) hm ha hab C [] N (by simp) (by
    intro τ _ hτ hl
    obtain ⟨σ, hs, hp⟩ := hC.2.2 τ hτ hl
    exact ⟨σ, hs, nil_prefix, hp⟩)
  simp only [hm.root, costBelow, nil_prefix, ↓reduceIte] at h
  rw [show grid (k + 1) N - (k + 1) = 4 + 2 * N by unfold grid; omega,
    Nat.pow_add, Nat.pow_mul]
  apply Nat.le_trans _ h
  change 16 * 4 ^ N ≤ 8 * 4 ^ N * 2
  omega

/-- A tree with cut sums bounded below by `2^(-k)` has a perfect subtree with the same
exponent and at least half the original lower bound. -/
theorem positive_perfect (ht : ∀ {σ τ}, σ <+: τ → T τ → T σ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) :
    ∃ R : List Bool → Prop, R [] ∧ (∀ {σ τ}, σ <+: τ → R τ → R σ) ∧
      (∀ σ, R σ → T σ) ∧
      (∀ σ, R σ → ∃ τ, σ <+: τ ∧ R (τ ++ [false]) ∧ R (τ ++ [true])) ∧
      Bound R a b (k + 1) := by
  obtain ⟨m, hm⟩ := infinite_flow ht ha hab hb
  refine ⟨support m, by simp [support, hm.root], hm.closed, ?_, hm.splits ha hab,
    hm.support_bound ha hab⟩
  intro σ hp
  exact Classical.byContradiction fun h => Nat.ne_of_gt hp (hm.zero σ h)

end Positive_Trees.Flow
