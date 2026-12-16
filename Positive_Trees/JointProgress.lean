module

public import Positive_Trees.DegreeCoding

@[expose] public section

namespace Positive_Trees

open Encodable Nat.Partrec Nat.Partrec.Code

namespace Joint

private def ready (a : Code) (i n t : ℕ) : Prop :=
  n ≤ t ∧ ∀ j < n, ∃ s < t, evaln t a (Nat.pair i (Nat.pair j s)) = some (encode true)

private def step (a : Code) (i t : ℕ) : Prop :=
  ∃ n < t + 2, ready a i n (t+1) ∧ ¬ready a i n t

private theorem ready_prim (a : Code) :
    PrimrecPred (fun z : ℕ × ℕ × ℕ => ready a z.1 z.2.1 z.2.2) := by
  have test : PrimrecRel (fun s (z : ℕ × ℕ × ℕ × ℕ) =>
      evaln z.2.2.2 a (Nat.pair z.2.1 (Nat.pair z.1 s)) = some (encode true)) := by
    have u : Primrec (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2) := Primrec.snd.comp .snd
    exact Primrec.eq.comp (primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.snd.comp u)).pair (.const a)).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp u)
          (Primrec₂.natPair.comp (Primrec.fst.comp .snd) .fst)))) (.const (some (encode true)))
  have hit : PrimrecRel (fun j (z : ℕ × ℕ × ℕ) => ∃ s < z.2.2,
      evaln z.2.2 a (Nat.pair z.1 (Nat.pair j s)) = some (encode true)) := by
    apply (test.exists_mem_list.comp (Primrec.list_range.comp
      (Primrec.snd.comp (Primrec.snd.comp .snd))) .id).primrecRel.of_eq
    simp
  apply ((Primrec.nat_le.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).and
    (hit.forall_mem_list.comp (Primrec.list_range.comp (Primrec.fst.comp .snd)) .id)).of_eq
  simp [ready]

private theorem step_prim (a : Code) : PrimrecRel (step a) := by
  have t : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2) := Primrec.snd.comp .snd
  have i : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have test : PrimrecRel (fun n (z : ℕ × ℕ) => ready a z.1 n (z.2 + 1) ∧
      ¬ready a z.1 n z.2) :=
    ((ready_prim a).comp (i.pair (Primrec.fst.pair (Primrec.succ.comp t)))).and
      ((ready_prim a).comp (i.pair (Primrec.fst.pair t))).not
  apply (test.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp .snd))) .id).primrecRel.of_eq
  intro j k
  simp only [step, List.mem_range]
  rfl

private theorem extend {a : Code} {i m n s t : ℕ}
    (h : ready a i n s) (hm : m ≤ n) (ht : s ≤ t) : ready a i m t := by
  refine ⟨hm.trans (h.1.trans ht), fun j hj => ?_⟩
  obtain ⟨k, hk, he⟩ := h.2 j (hj.trans_le hm)
  exact ⟨k, hk.trans_le ht, evaln_mono ht he⟩

private theorem enough {a : Code} {i n : ℕ}
    (h : ∀ j < n, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s))) :
    ∃ t, ready a i n t := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨s, hs⟩ := h n (by omega)
    obtain ⟨k, hk⟩ := evaln_complete.mp hs
    have hn := ht.1
    refine ⟨t + k + s + 1, by omega, fun j hj => ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact ⟨s, by omega, evaln_mono (by omega) hk⟩
    · exact (extend ht le_rfl (show t ≤ t+k+s+1 by omega)).2 j hlt

private theorem often (a : Code) (i : ℕ) :
    (∀ j, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s))) ↔
      ∀ n, ∃ t ≥ n, step a i t := by
  classical
  constructor
  · intro h n
    have he := enough (n := n+1) (fun j _ => h j)
    have hs := Nat.find_spec he
    have hl := hs.1
    generalize ht : Nat.find he = t at hs hl
    cases t with
    | zero => omega
    | succ t => exact ⟨t, by omega, n+1, by omega, hs, Nat.find_min he (by omega)⟩
  · intro h j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨t, ht⟩ := enough ih
      obtain ⟨k, hk, n, _, hn, hn'⟩ := h t
      have hj : j < n := lt_of_not_ge fun hle => hn' (extend ht hle hk)
      obtain ⟨s, _, he⟩ := hn.2 j hj
      exact ⟨s, evaln_sound he⟩

end Joint

open Joint in
/-- A uniform sequence of bits with infinitely many ones exactly on the given Π⁰₂ set. -/
theorem joint_progress {B : RealCode} (hB : IsPi02 B) :
    ∃ b : ℕ → ℕ → Bool, Primrec₂ b ∧ (∀ i n, b i (2*n) = false) ∧
      ∀ i, B i = true ↔ ∀ n, ∃ m ≥ n, b i m = true := by
  classical
  obtain ⟨a, he⟩ := pi02_eval hB
  let b (i m : ℕ) := decide (m % 2 = 1 ∧ step a i (m/2))
  have hb : Primrec₂ b :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 1)).and
      ((step_prim a).comp .fst (Primrec.nat_div.comp .snd (.const 2)))).decide.to₂
  refine ⟨b, hb, by simp [b], fun i => ?_⟩
  rw [he, often]
  constructor
  · intro h n
    obtain ⟨k, hk, hs⟩ := h n
    refine ⟨2*k+1, by omega, decide_eq_true ⟨by omega, ?_⟩⟩
    rwa [show (2*k+1)/2 = k by omega]
  · intro h n
    obtain ⟨m, hm, hs⟩ := h (2*n)
    exact ⟨m/2, by omega, (of_decide_eq_true hs).2⟩

end Positive_Trees
