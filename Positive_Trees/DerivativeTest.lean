module

public import Positive_Trees.Deletion
public import Positive_Trees.Threshold

@[expose] public section
namespace Positive_Trees.Hit

def W (K H : Set RealCode) (t p q n : ℕ) : ℕ → Prop
  | 0 => W0 K H t p q n
  | d+1 => ∀ s : ℕ, ∃ N, ∀ L ≥ N, ∀ A : Finset (Group L), A.card ≤ s →
      W K (remove H A) t p q n d

def R (K : Set RealCode) (d : ℕ) : Prop :=
  ∀ t ≥ 2, ∀ p q : ℕ, 0 < p → p < q → ∃ N, ∀ n ≥ N, W K ∅ t p q n d

theorem iter_shift (K : Set RealCode) (d : ℕ) :
    iterDeriv K (d+1) = derived (iterDeriv K d) := rfl

theorem test_iff {H : Set RealCode} (hh : Clopen H) (K : Set RealCode)
    {t : ℕ} (ht : 2 ≤ t) (p q n d : ℕ) :
    W K H t p q n d ↔ W0 (iterDeriv K d) H t p q n := by
  have ht' : 0 < t := by omega
  induction d generalizing H with
  | zero => rfl
  | succ d ih =>
    rw [W, iter_shift, w0_iff ht']
    constructor
    · intro hw
      obtain ⟨s,hs⟩ := erase_finite (iterDeriv K d) hh n
      obtain ⟨N,hN⟩ := hw s
      obtain ⟨A,ha,sub⟩ := hs N
      have hold := (ih (hh.remove_set A)).mp (hN N le_rfl A ha)
      exact threshold_mono ht (Finset.card_le_card sub) ((w0_iff ht').mp hold)
    · intro hold s
      obtain ⟨N,hN⟩ := retain_infinite (iterDeriv K d) hh n s
      refine ⟨N,fun L hl A ha => (ih (hh.remove_set A)).mpr ?_⟩
      exact (w0_iff ht').mpr (threshold_mono ht (Finset.card_le_card (hN L hl A ha)) hold)

/-- After `d` rounds of deletions the test depends only on the number of length-`n`
cylinders meeting the `d`th derivative of `K` outside the clopen set `H`. -/
theorem test_count {H : Set RealCode} (hh : Clopen H) (K : Set RealCode)
    {t : ℕ} (ht : 2 ≤ t) (p q n d : ℕ) :
    W K H t p q n d ↔
      q * (t-1)^(occupied (iterDeriv K d) H n).card <
        p * t^(occupied (iterDeriv K d) H n).card :=
  (test_iff hh K ht p q n d).trans (w0_iff (by omega))

/-- The depth-`d` tests for clopen sets meeting `K` pass exactly when the
`(d + 1)`st Cantor–Bendixson derivative of `K` is nonempty. -/
theorem r_iff (K : Set RealCode) (d : ℕ) :
    R K d ↔ (iterDeriv K (d+1)).Nonempty := by
  have h : Clopen ∅ := ⟨0,fun _ _ _ => Iff.rfl⟩
  rw [iter_nonempty_iff, infinite_iff]
  constructor
  · intro hr t ht p q hp hq
    obtain ⟨N,hN⟩ := hr t ht p q hp hq
    exact ⟨N, fun n hn => (test_iff h K ht p q n d).mp (hN n hn)⟩
  · intro hr t ht p q hp hq
    obtain ⟨N,hN⟩ := hr t ht p q hp hq
    exact ⟨N, fun n hn => (test_iff h K ht p q n d).mpr (hN n hn)⟩

theorem not_r_iff_finite (K : Set RealCode) (d : ℕ) :
    ¬ R K d ↔ (iterDeriv K d).Finite := by
  rw [r_iff, iter_nonempty_iff, Set.not_infinite]

theorem perfect_passes {T : Tree} (hp : Perfect T) (d : ℕ) :
    R {x | Path T x} d :=
  (r_iff _ d).mpr (iter_nonempty_iff.mpr (hp.rank d))

end Positive_Trees.Hit
