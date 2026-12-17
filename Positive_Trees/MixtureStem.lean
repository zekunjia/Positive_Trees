module

public import Positive_Trees.Stem
public import Positive_Trees.Frequent
public import Positive_Trees.MixtureMeasure

@[expose] public section

open MeasureTheory Positive_Trees.Fair

namespace Positive_Trees.Stem

/-- Admissible compact restrictions of the current pool. -/
def Eligible (p : Stem) (a : ℝ) : Mixture.Class :=
  {K | K ⊆ p.pool ∧ IsCompact K ∧ a ≤ μ.real K}

/-- A restriction survives a later stem if its intersection with the new pool
is still large and the rows just fixed by the stem all satisfy the restriction. -/
def Compatible (p r : Stem) (a : ℝ) : Mixture.Class :=
  {K | IsCompact K ∧ a / 4 * μ.real r.pool ≤ μ.real (K ∩ r.pool) ∧
    ∀ G, Fits r.stem (K ∩ r.pool) G → Fits p.stem K G}

private theorem keep_all {M : Mixture} {A B : Mixture.Class}
    (h : M.frequent A) (hb : Mixture.All B M) : M.frequent (A ∩ B) := by
  have hu : M.frequent ((A ∩ B) ∪ Bᶜ) := h.mono (by
    intro K hK
    by_cases hk : K ∈ B
    · exact Or.inl ⟨hK, hk⟩
    · exact Or.inr hk)
  exact hu.union.resolve_right hb.infrequent

private def follow (A : ℕ → Mixture.Class) (w : List RealCode) (n : ℕ) : Mixture.Class :=
  {K | K ∈ A n ∧ ∀ x ∈ w, x ∈ K}

/-- Shrink the pool once, so that every subsequent refinement retains a frequent
collection of compatible restrictions from the given mixture. -/
theorem refine_mix_size {p : Stem} {a : ℝ} (ha : 0 < a) (M : Mixture)
    (hm : Mixture.All (p.Eligible a) M) :
    ∃ q ≤ p, q.stem = p.stem ∧ a / 2 ≤ μ.real q.pool ∧ ∀ r ≤ q, M.frequent (p.Compatible r a) := by
  have hc : Mixture.All {K | IsCompact K} M := hm.mono (fun _ h => h.2.1)
  obtain ⟨C, hs, hC, hmass, A, hanti, hfreq, htest⟩ := M.core μ p.compact ha
    (hm.mono (fun _ h => ⟨h.1, h.2.2⟩))
  have extend (w : List RealCode) (hw : ∀ n, M.frequent (follow A w n)) (n : ℕ) :
      ∀ᵐ x ∂μ, x ∈ C → M.frequent (follow A (w ++ [x]) n) := by
    have hmany : ∀ D ⊆ C, IsCompact D → 0 < μ.real D →
        ∃ b : ℝ, 0 < b ∧ M.frequent {K | K ∈ follow A w n ∧ b ≤ μ.real (K ∩ D)} := by
      intro D hd hD hp
      obtain ⟨m, hmt⟩ := htest D hd hD
      refine ⟨a / 4 * μ.real D, mul_pos (div_pos ha (by linarith)) hp,
        (hw (max n m)).mono ?_⟩
      intro K hK
      exact ⟨⟨hanti (le_max_left n m) hK.1, hK.2⟩, hmt K (hanti (le_max_right n m) hK.1)⟩
    filter_upwards [M.frequent_ae μ hc (follow A w n) hC hmany] with x hx
    intro hcx
    refine (hx hcx).mono ?_
    rintro K ⟨⟨hK, hk⟩, hxK⟩
    refine ⟨hK, ?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hk y hy
    · simpa only [List.mem_singleton.mp hy] using hxK
  let q : Stem := {
    stem := p.stem
    pool := C
    compact := hC
    positive := (half_pos ha).trans_le hmass
    side := fun w => p.side w ∧ ∀ n, M.frequent (follow A w n)
    start := ⟨p.start, fun n => (hfreq n).mono fun _ hk => ⟨hk, by simp⟩⟩
    next := by
      rintro w ⟨hw, hf⟩
      filter_upwards [p.next w hw, ae_all_iff.mpr (extend w hf)] with x hx hg
      exact fun hcx => ⟨hx (hs hcx), fun n => hg n hcx⟩ }
  have hqp : q ≤ p := ⟨hs, [], by simp [q], by simp, fun _ h => h.1⟩
  refine ⟨q, hqp, rfl, hmass, ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := htest r.pool (pool_mono hr) r.compact
  obtain ⟨_, w, hw, _, hside⟩ := hr
  have hsw : q.side w := by simpa using hside [] r.start
  refine (keep_all (hsw.2 n) hc).mono ?_
  rintro K ⟨⟨hK, hk⟩, hcompact⟩
  refine ⟨hcompact, hn K hK, ?_⟩
  intro G hG
  rw [hw] at hG
  exact fits_append hG hk Set.inter_subset_left

theorem refine_mix {p : Stem} {a : ℝ} (ha : 0 < a) (M : Mixture)
    (hm : Mixture.All (p.Eligible a) M) :
    ∃ q ≤ p, ∀ r ≤ q, M.frequent (p.Compatible r a) := by
  obtain ⟨q,hq,_,_,h⟩ := refine_mix_size ha M hm
  exact ⟨q,hq,h⟩

end Positive_Trees.Stem
