module

public import Positive_Trees.Paths
public import Positive_Trees.Flow
public import Mathlib.Data.List.Dedup

@[expose] public section

open List

namespace Positive_Trees.Content

open Flow

variable {T : Tree} {a b k N D E : ℕ} {C : List Word} {F : ℕ → Option Word}

def Clears (k D : ℕ) (C : List Word) : Prop :=
  k ≤ D ∧ ∀ σ ∈ C, σ.length ≤ D

def Lower (a b k D : ℕ) (C : List Word) : Prop :=
  2 ^ (D - k) ≤ (C.map (weight a b D)).sum

private theorem rescale (ha : 1 ≤ a) (hab : a ≤ b) (h : D ≤ E)
    (hl : ∀ σ ∈ C, σ.length ≤ D) :
    2 ^ (E - D) * (C.map (weight a b D)).sum = (C.map (weight a b E)).sum := by
  induction C with
  | nil => simp
  | cons σ C ih =>
    have he := Nat.le_trans (exponent_le ha hab σ.length) (hl σ mem_cons_self)
    rw [map_cons, sum_cons, Nat.mul_add, ih (fun x hx => hl x (mem_cons_of_mem _ hx)),
      map_cons, sum_cons]
    unfold weight
    rw [← Nat.pow_add, show E - D + (D - exponent a b σ.length) =
      E - exponent a b σ.length by omega]

private theorem lower_up (ha : 1 ≤ a) (hab : a ≤ b) (hc : Clears k D C) (h : D ≤ E) :
    Lower a b k D C ↔ Lower a b k E C := by
  unfold Lower
  have hk := hc.1
  rw [← Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 2) (n := E-D)),
    rescale ha hab h hc.2, ← Nat.pow_add, show E - D + (D - k) = E - k by omega]

theorem clears_exists (k : ℕ) (C : List Word) : ∃ D, Clears k D C := by
  induction C with
  | nil => exact ⟨k, Nat.le_refl _, by simp⟩
  | cons σ C ih =>
    obtain ⟨D, hk, hd⟩ := ih
    refine ⟨max D σ.length, Nat.le_trans hk (Nat.le_max_left _ _), ?_⟩
    intro τ ht
    rcases mem_cons.mp ht with rfl | ht
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (hd τ ht) (Nat.le_max_left _ _)

theorem lower_iff (ha : 1 ≤ a) (hab : a ≤ b) (hd : Clears k D C) (he : Clears k E C) :
    Lower a b k D C ↔ Lower a b k E C := by
  rcases Nat.le_total D E with h | h
  · exact lower_up ha hab hd h
  · exact (lower_up ha hab he h).symm

private theorem clears_grid (hc : Cut T N C) (k : ℕ) : Clears k (grid k N) C := by
  refine ⟨by unfold grid; omega, ?_⟩
  intro σ hs
  have := (hc.2.1 σ hs).2
  unfold grid
  omega

theorem bound_iff_max (T : Tree) (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    Bound T a b k ↔ ∀ N C, Cut T N C →
      2 ^ (max k N - k) ≤ (C.map (weight a b (max k N))).sum := by
  unfold Bound
  refine forall_congr' fun N => forall_congr' fun C => imp_congr_right fun hc => ?_
  exact lower_iff ha hab (clears_grid hc k) ⟨Nat.le_max_left _ _,
    fun σ hs => Nat.le_trans (hc.2.1 σ hs).2 (Nat.le_max_right _ _)⟩

def Covers (T : Tree) (F : ℕ → Option Word) : Prop :=
  ∀ x, Path T x → ∃ i n, F i = some (seg x n)

def listed (F : ℕ → Option Word) (n : ℕ) : List Word :=
  (List.range n).filterMap F

def CoverBound (T : Tree) (a b k : ℕ) : Prop :=
  ∀ F, Covers T F → ∃ n C, C <+ listed F n ∧
    C.Pairwise (fun σ τ => ¬ σ <+: τ ∧ ¬ τ <+: σ) ∧
    (∀ x, Path T x → ∃ d, seg x d ∈ C) ∧
    (∀ D, Clears k D C → Lower a b k D C)

private theorem listed_mem {n : ℕ} {σ : Word} :
    σ ∈ listed F n ↔ ∃ i < n, F i = some σ := by
  simp [listed]

theorem covered_level (ht : Closed T) (hf : Covers T F) :
    ∃ n, ∀ τ, T τ → τ.length = n → ∃ σ ∈ listed F n, σ <+: τ := by
  by_contra! he
  let S : Tree := fun τ => T τ ∧ ∀ σ ∈ listed F τ.length, ¬ σ <+: τ
  have hs : Closed S := by
    intro τ ρ hp h
    refine ⟨ht hp h.1, ?_⟩
    intro σ hm hσ
    obtain ⟨i, hi, hF⟩ := listed_mem.mp hm
    exact h.2 σ (listed_mem.mpr ⟨i, Nat.lt_of_lt_of_le hi hp.length_le, hF⟩) (hσ.trans hp)
  have hi : InfiniteTree S := by
    intro n
    obtain ⟨τ, hτ, hl, hav⟩ := he n
    exact ⟨τ, ⟨hτ, by rw [hl]; exact hav⟩, hl⟩
  obtain ⟨x, hx⟩ := infinite_path hs hi
  obtain ⟨i, d, hF⟩ := hf x (fun n => (hx n).1)
  have hm : seg x d ∈ listed F (seg x (i + 1 + d)).length := by
    apply listed_mem.mpr
    exact ⟨i, by rw [seg_length]; omega, hF⟩
  exact (hx _).2 _ hm (seg_mono x (by omega))

theorem trim (ht : Closed T) (hc : ∀ τ, T τ → τ.length = N → ∃ σ ∈ C, σ <+: τ) :
    ∃ A, A <+ C ∧ Cut T N A := by
  classical
  let keep (σ : Word) := T σ ∧ σ.length ≤ N ∧ ∀ ρ ∈ C, ρ <+: σ → σ = ρ
  let A := C.dedup.filter fun σ => decide (keep σ)
  have mem (σ : Word) : σ ∈ A ↔ σ ∈ C ∧ keep σ := by simp [A]
  refine ⟨A, filter_sublist.trans (dedup_sublist C), ?_, ?_, ?_⟩
  · have nd : A.Nodup := (nodup_dedup C).filter _
    refine nd.imp_of_mem ?_
    intro σ τ hs ht' hne
    obtain ⟨hs, _, _, hσ⟩ := (mem σ).mp hs
    obtain ⟨ht', _, _, hτ⟩ := (mem τ).mp ht'
    exact ⟨fun h => hne (hτ _ hs h).symm, fun h => hne (hσ _ ht' h)⟩
  · intro σ hs
    obtain ⟨_, hσ, hl, _⟩ := (mem σ).mp hs
    exact ⟨hσ, hl⟩
  · intro τ hτ hl
    obtain ⟨x, hx, hp⟩ := hc τ hτ hl
    have ex : ∃ d, ∃ σ ∈ C, σ <+: τ ∧ σ.length = d := ⟨_, x, hx, hp, rfl⟩
    obtain ⟨σ, hs, hσ, he⟩ := Nat.find_spec ex
    refine ⟨σ, (mem σ).mpr ⟨hs, ht hσ hτ, hl ▸ hσ.length_le, ?_⟩, hσ⟩
    intro ρ hr hr'
    have hmin := Nat.find_min' ex (m := ρ.length) ⟨ρ, hr, hr'.trans hσ, rfl⟩
    exact (hr'.eq_of_length_le (by omega)).symm

private theorem cut_hits_paths (hc : Cut T N C) (x : RealCode) (hx : Path T x) :
    ∃ d, seg x d ∈ C := by
  obtain ⟨σ, hs, hp⟩ := hc.2.2 (seg x N) (hx N) (seg_length _ _)
  have hl : σ.length ≤ N := (hc.2.1 σ hs).2
  have p := prefix_of_prefix_length_le hp (seg_mono x hl) (by simp)
  exact ⟨σ.length, (p.eq_of_length (by simp)) ▸ hs⟩

private theorem listed_get (C : List Word) (n : ℕ) :
    listed (fun i => C[i]?) n = C.take n := by
  unfold listed
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, filterMap_append, ih, take_add_one]
    cases h : C[n]? <;> simp [h]

private theorem sum_mono {A B : List ℕ} (h : A <+ B) : A.sum ≤ B.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [sum_cons]; omega
  | cons_cons _ _ ih => rw [sum_cons, sum_cons]; omega

def PartialBound (T : Tree) (a b k : ℕ) : Prop :=
  ∀ F, Covers T F → ∃ n, ∀ D, Clears k D (listed F n) → Lower a b k D (listed F n)

private theorem cover_of_bound (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Bound T a b k) : CoverBound T a b k := by
  intro F hf
  obtain ⟨N, hN⟩ := covered_level ht hf
  obtain ⟨C, sub, hc⟩ := trim ht hN
  refine ⟨N, C, sub, hc.1, cut_hits_paths hc, ?_⟩
  intro D hd
  exact (lower_iff ha hab (clears_grid hc k) hd).mp (hb N C hc)

private theorem partial_of_cover (h : CoverBound T a b k) : PartialBound T a b k := by
  intro F hf
  obtain ⟨n, C, sub, _, _, hlow⟩ := h _ hf
  refine ⟨n, ?_⟩
  intro D hd
  have hc : Clears k D C := ⟨hd.1, fun σ hs => hd.2 σ (sub.subset hs)⟩
  exact Nat.le_trans (hlow D hc) (sum_mono (sub.map _))

private theorem bound_of_partial (h : PartialBound T a b k) : Bound T a b k := by
  intro N C hc
  have covers : Covers T (fun i => C[i]?) := by
    intro x hx
    obtain ⟨d, hd⟩ := cut_hits_paths hc x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    exact ⟨i, d, hi⟩
  obtain ⟨n, hlow⟩ := h _ covers
  rw [listed_get] at hlow
  have sub := take_sublist n C
  have hD := clears_grid hc k
  have hc' : Clears k (grid k N) (C.take n) := ⟨hD.1, fun σ hs => hD.2 σ (sub.subset hs)⟩
  exact Nat.le_trans (hlow _ hc') (sum_mono (sub.map _))

theorem bound_iff_covers (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    Bound T a b k ↔ CoverBound T a b k :=
  ⟨cover_of_bound ht ha hab, fun h => bound_of_partial (partial_of_cover h)⟩

/-- The finite cut bound holds exactly when each countable cylinder cover of the path
set has a finite partial sum of rounded weights reaching the same bound. -/
theorem bound_iff_partial (ht : Closed T) (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    Bound T a b k ↔ PartialBound T a b k :=
  ⟨fun h => partial_of_cover (cover_of_bound ht ha hab h), bound_of_partial⟩

theorem rounding_sandwich (hb : 0 < b) (a n : ℕ) :
    2 ^ (a * n) ≤ (2 ^ exponent a b n : ℕ) ^ b ∧
    (2 ^ exponent a b n : ℕ) ^ b < 2 ^ b * 2 ^ (a * n) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  have hu : exponent a b n * b ≤ a * n + b - 1 := Nat.div_mul_le_self _ _
  have hl : a * n + b - 1 ≤ exponent a b n * b + b - 1 :=
    (Nat.div_le_iff_le_mul hb).mp (Nat.le_refl _)
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

end Positive_Trees.Content
