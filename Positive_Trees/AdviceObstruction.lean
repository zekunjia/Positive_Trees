module

public import Positive_Trees.AdviceLabels

public section

namespace Positive_Trees.CompactGame

variable {k : ℕ} {a : BackArthur} {q : Query} {E : Eval} {A : Set RealCode}
    {h : List ℕ}

private theorem at_stop (w : BackWin k E a q A h) {b : ℕ} (stop : some b ∈ a (q,h)) :
    Reply E q A b := by
  cases w with
  | done stop' legal =>
    have eq := Option.some.inj (Part.mem_unique stop stop')
    exact eq.symm ▸ legal
  | ask query _ _ =>
    cases Part.mem_unique stop query

private theorem at_query (w : BackWin k E a q A h) (query : none ∈ a (q,h)) :
    ∃ i : Fin k, ∀ j : Fin k, j ≠ i → BackWin k E a q A (j.val :: h) := by
  cases w with
  | done stop _ => cases Part.mem_unique stop query
  | ask _ i next => exact ⟨i, next⟩

private theorem common_reply (hk : 2 ≤ k) (K : Fin (k-1) → Set RealCode)
    (i₀ : Fin (k-1)) (w : BackWin k E a q (K i₀) h)
    (win : ∀ i, BackWin k E a q (K i) h) :
    ∃ b, ∀ i, Reply E q (K i) b := by
  classical
  induction w with
  | @done h b stop _ =>
    exact ⟨b, fun i => at_stop (win i) stop⟩
  | @ask h query j next ih =>
    have ex (i : Fin (k-1)) :
        ∃ y : Fin k, (i = i₀ → y = j) ∧
          ∀ z : Fin k, z ≠ y → BackWin k E a q (K i) (z.val :: h) := by
      by_cases eq : i = i₀
      · subst i
        exact ⟨j, fun _ => rfl, next⟩
      obtain ⟨y, hy⟩ := at_query (win i) query
      exact ⟨y, fun e => (eq e).elim, hy⟩
    choose f hf cont using ex
    have miss : ∃ z, ∀ i, z ≠ f i := by
      by_contra! contrary
      have hit : Function.Surjective f := by
        intro z
        obtain ⟨i, hi⟩ := contrary z
        exact ⟨i, hi.symm⟩
      have le := Fintype.card_le_of_surjective f hit
      rw [Fintype.card_fin, Fintype.card_fin] at le
      omega
    obtain ⟨z, hz⟩ := miss
    refine ih z ?_ (fun i => cont i z (hz i))
    rw [← hf i₀ rfl]
    exact hz i₀

/-- If k−1 cells suffice, no adaptive use of k labels with a single hidden
exclusion can solve the compact-advice problem. -/
theorem prob_not_to_error {ε : ℝ} {k : ℕ} (hk : 2 ≤ k) (he : ε < 1)
    (h : Fits (k-1) ε) : ¬ ProbToError ε k oracleEval := by
  have lower : 2 ≤ k-1 := by
    by_contra! lt
    rw [show k-1 = 1 by omega] at h
    have le : 1 / ((1 : ℕ) : ℝ) ≤ ε := h.elim (fun t => t.le) (fun t => t.1.ge)
    norm_num at le
    exact he.not_ge le
  obtain ⟨q, K, legal, avoids⟩ := partition_query lower h
  rintro ⟨a, _, win⟩
  have all (i) := win q (K i) (legal i)
  let i : Fin (k-1) := ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := common_reply hk K i (all i) all
  let j : Fin (k-1) := ⟨b, (avoids i b (hb i)).1⟩
  exact (avoids j b (hb j)).2 rfl

end Positive_Trees.CompactGame
