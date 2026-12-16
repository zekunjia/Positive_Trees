module

public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace Positive_Trees.DNCFamily

/-- Enumerate the words of length `n` over the alphabet `{0, 1, 2, 3}`. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range 4).flatMap fun a => (words n).map (a :: ·)

theorem words_prim : Primrec words := by
  let step (_ : ℕ) (L : List (List ℕ)) := (List.range 4).flatMap fun a => L.map (a :: ·)
  have hs : Primrec₂ step :=
    Primrec.list_flatMap (.const (List.range 4))
      (Primrec.list_map (Primrec.snd.comp .fst)
        (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂
  apply (Primrec.nat_rec₁ ([[]] : List (List ℕ)) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step n) ih

theorem mem_words {v : List ℕ} {n : ℕ} :
    v ∈ words n ↔ v.length = n ∧ ∀ j < n, v.getD j 0 < 4 := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons a v =>
      simp [words, ih, Nat.forall_lt_succ_left, and_assoc, and_left_comm, and_comm]

/-- Match the fixed initial segment, and avoid the forbidden digit thereafter. -/
def fits (w b v : List ℕ) : Prop :=
  ∀ j < v.length, if j < w.length then v.getD j 0 = w.getD j 0 else v.getD j 0 ≠ b.getD j 0

/-- Decide the prefix and digit restrictions without unfolding `fits` at the call site. -/
instance (w b v : List ℕ) : Decidable (fits w b v) := by
  unfold fits
  infer_instance

theorem fits_prim (w : List ℕ) : PrimrecRel (fits w) := by
  have digit : PrimrecRel (fun j : ℕ => fun p : List ℕ × List ℕ =>
      if j < w.length then p.2.getD j 0 = w.getD j 0 else p.2.getD j 0 ≠ p.1.getD j 0) := by
    have hv : Primrec (fun p : ℕ × List ℕ × List ℕ => p.2.2.getD p.1 0) :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp .snd) .fst
    have hi : PrimrecPred (fun p : ℕ × List ℕ × List ℕ => p.1 < w.length) :=
      Primrec.nat_lt.comp .fst (.const w.length)
    have hw := Primrec.eq.comp hv ((Primrec.list_getD 0).comp (.const w) .fst)
    have hb := Primrec.eq.comp hv ((Primrec.list_getD 0).comp (Primrec.fst.comp .snd) .fst)
    refine ((hi.and hw).or (hi.not.and hb.not)).primrecRel.of_eq ?_
    intro j p
    by_cases h : j < w.length <;> simp [h]
  refine (digit.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).primrecRel.of_eq ?_
  intro b v
  simp [fits]

end Positive_Trees.DNCFamily
