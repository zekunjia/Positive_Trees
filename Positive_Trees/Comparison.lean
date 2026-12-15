module

public import Positive_Trees.Padding

@[expose] public section

open List

namespace Positive_Trees

open Flow

noncomputable def levelWords (T : Tree) (N : ℕ) : Finset Word := by
  classical
  exact (Finset.univ.filter fun f : Fin N → Bool => T (List.ofFn f)).image List.ofFn

theorem card_levelWords (T : Tree) (N : ℕ) : (levelWords T N).card = width T N := by
  unfold levelWords width
  exact Finset.card_image_of_injective _ List.ofFn_injective

private theorem as_bits {σ : Word} {N : ℕ} (h : σ.length = N) :
    ∃ f : Fin N → Bool, List.ofFn f = σ := by
  subst N
  exact ⟨σ.get, List.ofFn_get σ⟩

theorem mem_levelWords {T : Tree} {N : ℕ} {σ : Word} :
    σ ∈ levelWords T N ↔ T σ ∧ σ.length = N := by
  classical
  unfold levelWords
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_filter.mp hf).2, List.length_ofFn⟩
  · rintro ⟨hs, hl⟩
    obtain ⟨f, rfl⟩ := as_bits hl
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

theorem level_cut (T : Tree) (N : ℕ) : Cut T N (levelWords T N).toList := by
  have mem (σ : Word) : σ ∈ (levelWords T N).toList ↔ T σ ∧ σ.length = N :=
    Finset.mem_toList.trans mem_levelWords
  refine ⟨?_, fun σ hs => ⟨((mem σ).mp hs).1, ((mem σ).mp hs).2.le⟩, ?_⟩
  · refine (levelWords T N).nodup_toList.imp_of_mem ?_
    intro σ τ hs ht ne
    have eq := ((mem σ).mp hs).2.trans ((mem τ).mp ht).2.symm
    exact ⟨fun p => ne (p.eq_of_length eq), fun p => ne (p.eq_of_length eq.symm).symm⟩
  · exact fun τ ht hl => ⟨τ, (mem τ).mpr ⟨ht, hl⟩, List.prefix_refl _⟩

private def extensions (N : ℕ) (σ : Word) : Finset Word :=
  Finset.univ.image fun f : Fin (N - σ.length) → Bool => σ ++ List.ofFn f

private theorem mem_extensions {σ τ : Word} {N : ℕ} (p : σ <+: τ) (ht : τ.length = N) :
    τ ∈ extensions N σ := by
  obtain ⟨ρ, rfl⟩ := p
  rw [List.length_append] at ht
  obtain ⟨f, hf⟩ := as_bits (show ρ.length = N - σ.length by omega)
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, by rw [hf]⟩

private theorem card_extensions {σ : Word} {N D : ℕ} (h : N ≤ D) (hs : σ.length ≤ N) :
    2 ^ (D - N) * (extensions N σ).card ≤ weight 1 1 D σ := by
  unfold extensions
  refine (Nat.mul_le_mul_left _ Finset.card_image_le).trans ?_
  rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool, ← Nat.pow_add]
  have eq : D - N + (N - σ.length) = D - exponent 1 1 σ.length := by
    unfold exponent
    omega
  exact Nat.le_of_eq (congrArg (fun i => 2 ^ i) eq)

private theorem scaled_le_iff {N D k w : ℕ} (hN : N ≤ D) (hk : k ≤ D) :
    2 ^ (D - k) ≤ 2 ^ (D - N) * w ↔ 2 ^ N ≤ 2 ^ k * w := by
  rw [← Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 2) (n := k)),
    ← Nat.pow_add, Nat.add_sub_of_le hk, Nat.mul_left_comm]
  rw [← Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 2) (n := D - N))
    (n := 2 ^ N), ← Nat.pow_add, Nat.sub_add_cancel hN]

private theorem cover_estimate {N D : ℕ} (h : N ≤ D)
    (C : List Word) (bounded : ∀ σ ∈ C, σ.length ≤ N)
    (S : Finset Word)
    (cover : ∀ τ ∈ S, τ.length = N ∧ ∃ σ ∈ C, σ <+: τ) :
    2 ^ (D - N) * S.card ≤ (C.map (weight 1 1 D)).sum := by
  induction C generalizing S with
  | nil =>
    have emp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ ht => by
      obtain ⟨σ, hs, _⟩ := (cover τ ht).2
      simp at hs
    simp [emp]
  | cons σ C ih =>
    let A := extensions N σ
    have sub : S ⊆ A ∪ (S \ A) := by
      intro τ ht
      by_cases ha : τ ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ht, ha⟩))
    have rest : ∀ τ ∈ S \ A, τ.length = N ∧ ∃ ρ ∈ C, ρ <+: τ := by
      intro τ ht
      obtain ⟨hm, ha⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨hl, ρ, hr, hp⟩ := cover τ hm
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (ha (mem_extensions hp hl)).elim
      · exact ⟨hl, ρ, hr, hp⟩
    rw [List.map_cons, List.sum_cons]
    refine (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans
      (Finset.card_union_le _ _))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (card_extensions h (bounded σ List.mem_cons_self))
      (ih (fun ρ hr => bounded ρ (List.mem_cons_of_mem _ hr)) _ rest)

private theorem level_cost (C : List Word) {N : ℕ}
    (hl : ∀ σ ∈ C, σ.length = N) (D : ℕ) :
    (C.map (weight 1 1 D)).sum = 2 ^ (D - N) * C.length := by
  induction C with
  | nil => simp
  | cons σ C ih =>
    rw [List.map_cons, List.sum_cons, ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem _ hρ)),
      List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [weight, exponent, hl σ List.mem_cons_self]

theorem bound_one_iff (T : Tree) (k : ℕ) :
    Bound T 1 1 k ↔ ∀ N : ℕ, 2 ^ N ≤ 2 ^ k * width T N := by
  have compare (N : ℕ) := scaled_le_iff (w := width T N)
    (show N ≤ grid k N by unfold grid; omega) (show k ≤ grid k N by unfold grid; omega)
  constructor
  · intro hb N
    have hc := hb N _ (level_cut T N)
    have lev : ∀ σ ∈ (levelWords T N).toList, σ.length = N :=
      fun _ hs => (mem_levelWords.mp (Finset.mem_toList.mp hs)).2
    rw [level_cost _ lev, Finset.length_toList, card_levelWords] at hc
    exact (compare N).mp hc
  · intro hw N C hc
    refine ((compare N).mpr (hw N)).trans ?_
    rw [← card_levelWords]
    refine cover_estimate (by unfold grid; omega) C (fun σ hs => (hc.2.1 σ hs).2) _ ?_
    intro τ ht
    obtain ⟨hm, hl⟩ := mem_levelWords.mp ht
    exact ⟨hl, hc.2.2 τ hm hl⟩

/-- Positive measure is equivalent to a uniform positive lower bound on the sums of
cylinder measures over all finite cuts. -/
theorem positive_iff_bound (T : Tree) : Positive T ↔ ∃ k, Bound T 1 1 k :=
  exists_congr fun k => (bound_one_iff T k).symm

theorem Padding.not_positive (T : Tree) : ¬ Positive (Padding.pad T) := by
  rintro ⟨k, hk⟩
  obtain ⟨n, hn, hcard⟩ := Padding.pad_null T (k + 1)
  have hw := hcard (levelWords (Padding.pad T) n) (fun _ hs => mem_levelWords.mp hs)
  rw [card_levelWords] at hw
  have bad := (hk n).trans (Nat.mul_le_mul_left _ hw)
  rw [← Nat.pow_add] at bad
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k + (n - (k+1)) < n by omega)).not_ge bad

end Positive_Trees
