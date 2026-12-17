module

public import Positive_Trees.AdviceLabels

@[expose] public section

namespace Positive_Trees.CompactGame

open Fair MeasureTheory

/-- Winning play tree when the source problem has one hidden forbidden label. -/
inductive FrontWin (ε : ℝ) (E : Eval) (a : Arthur) {k : ℕ} (i : Fin k) :
    List ℕ → Prop where
  | done {h : List ℕ} {b : ℕ} (stop : Sum.inr b ∈ a h) (lt : b < k)
      (ne : b ≠ i.val) : FrontWin ε E a i h
  | ask {h : List ℕ} {q : Query} {K : Set RealCode} (query : Sum.inl q ∈ a h)
      (legal : Admissible ε E q K)
      (next : ∀ b, Reply E q K b → FrontWin ε E a i (b :: h)) : FrontWin ε E a i h

def ErrorToProb (k : ℕ) (ε : ℝ) (E : Eval) : Prop :=
  ∃ a : Arthur, Partrec a ∧ ∀ i : Fin k, FrontWin ε E a i []

variable {k : ℕ} {ε : ℝ} {E : Eval}

theorem error_to_prob (hk : 2 ≤ k) (hf : Fits k ε) : ErrorToProb k ε oracleEval := by
  obtain ⟨q,K,legal,correct⟩ := partition_query hk hf
  let act (h : List ℕ) : Query ⊕ ℕ := List.casesOn h (Sum.inl q) fun b _ => Sum.inr b
  have ha : Primrec act :=
    Primrec.list_casesOn (h := fun _ p => Sum.inr p.1) .id (.const (Sum.inl q))
      (Primrec.sumInr.comp (Primrec.fst.comp Primrec.snd)).to₂
  refine ⟨fun h => Part.some (act h), ha.to_comp, fun i =>
    .ask (Part.mem_some _) (legal i) (fun b hb =>
      .done (Part.mem_some _) (correct i b hb).1 (correct i b hb).2)⟩

theorem not_fits_iff : ¬ Fits k ε ↔
    ε < 1 / (k : ℝ) ∨ (ε = 1 / (k : ℝ) ∧ ¬ ∃ r : ℕ, k = 2^r) := by
  unfold Fits
  rcases lt_trichotomy ε (1 / (k : ℝ)) with h | h | h
  · simp only [h, h.not_gt, h.ne]; simp
  · simp [h]
  · simp only [h, h.not_gt, h.ne']; simp

private theorem common (hk : 2 ≤ k) (hn : ¬ Fits k ε)
    {q : Query} (K : Fin k → Set RealCode) (ha : ∀ i, Admissible ε E q (K i)) :
    ∃ b, ∀ i, Reply E q (K i) b := by
  have meet : ∃ x, ∀ i, x ∈ K i := by
    rcases not_fits_iff.mp hn with h | ⟨rfl,nd⟩
    · by_contra! bad
      have top : (⋃ i, (K i)ᶜ) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨i,hi⟩ := bad x
        exact Set.mem_iUnion.mpr ⟨i,hi⟩
      have bound : (1 : ℝ) ≤ k * ε := by
        have hμ := measureReal_iUnion_fintype_le (fun i => (K i)ᶜ) (μ := μ)
        rw [top,probReal_univ] at hμ
        refine hμ.trans ((Finset.sum_le_sum (g := fun _ => ε) ?_).trans ?_)
        · intro i _
          rw [probReal_compl_eq_one_sub (ha i).1.isClosed.measurableSet]
          exact sub_le_comm.mp (ha i).2.1
        · simp
      exact (not_lt_of_ge bound) (by
        rw [mul_comm]
        exact (lt_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)).mp h)
    · exact compact_advice_intersection hk nd K (fun i => (ha i).1) (fun i => (ha i).2.1)
  obtain ⟨x,hx⟩ := meet
  let j : Fin k := ⟨0, by omega⟩
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp ((ha j).2.2 x (hx j))
  exact ⟨b, fun i => ⟨x,hx i,hb⟩⟩

private theorem incompatible (hk : 2 ≤ k) (hn : ¬ Fits k ε)
    {a : Arthur} {h : List ℕ} {j : Fin k} (win : FrontWin ε E a j h)
    (all : ∀ i : Fin k, FrontWin ε E a i h) : False := by
  classical
  induction win with
  | @done h b stop lt _ =>
    cases all ⟨b, lt⟩ with
    | done s _ ne => exact ne (Sum.inr.inj (Part.mem_unique s stop))
    | ask s _ _ => cases Part.mem_unique s stop
  | @ask h q K ask legal go ih =>
    have cont (i : Fin k) : ∃ A, Admissible ε E q A ∧
        ∀ b, Reply E q A b → FrontWin ε E a i (b :: h) := by
      cases all i with
      | done s _ _ => cases Part.mem_unique s ask
      | @ask _ v V s hv next =>
        cases Sum.inl.inj (Part.mem_unique s ask)
        exact ⟨V,hv,next⟩
    choose A ha step using cont
    let B (i : Fin k) := if i = j then K else A i
    have ok (i) : Admissible ε E q (B i) := by unfold B; split <;> [exact legal; exact ha i]
    obtain ⟨b, hb⟩ := common hk hn B ok
    have atj : Reply E q K b := by simpa [B] using hb j
    apply ih b atj
    intro i
    by_cases eq : i = j
    · subst i
      exact go b atj
    · exact step i b (by simpa [B,eq] using hb i)

/-- The exact threshold for finite error to reduce to compact advice. -/
theorem error_to_prob_iff (hk : 2 ≤ k) :
    ErrorToProb k ε oracleEval ↔ Fits k ε := by
  refine ⟨?_,error_to_prob hk⟩
  rintro ⟨a,_,all⟩
  by_contra hn
  exact incompatible hk hn (all ⟨0, by omega⟩) all

end Positive_Trees.CompactGame
