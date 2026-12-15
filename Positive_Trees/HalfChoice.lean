module

public import Positive_Trees.FiniteChoice
public import Positive_Trees.BranchChoice

@[expose] public section

namespace Positive_Trees.ChoiceTree

open Encodable List

variable (P : Word → ℕ → Bool) (w : Word)

/-- Keep the first decision, including at nodes where both children eventually fail. -/
private def choice : ℕ → Option Bool
  | 0 => none
  | n+1 => choice n <|> cond (P (w ++ [false]) n)
      (cond (P (w ++ [true]) n) none (some false)) (some true)

private theorem stable {n m : ℕ} {b : Bool} (h : choice P w n = some b) (hn : n ≤ m) :
    choice P w m = some b := by
  induction hn with
  | refl => exact h
  | step _ ih => rw [choice, ih]; rfl

private def test (v : Word) : Bool :=
  let b := v.getD 0 false
  (choice P w v.length).getD b == b

private def family : Tree := fun v => test P w v = true

private theorem closed : Closed (family P w) := by
  rintro s _ ⟨v, rfl⟩ h
  cases s with
  | nil => rfl
  | cons b s =>
    simp only [family, test, cons_append, getD_cons_zero, length_cons, length_append,
      beq_iff_eq] at *
    cases he : choice P w (s.length + 1) with
    | none => rfl
    | some c =>
      rw [stable P w he (show s.length + 1 ≤ s.length + v.length + 1 by omega)] at h
      exact h

private theorem half (n : ℕ) : 2^n ≤ 2 * width (family P w) n := by
  classical
  cases n with
  | zero => simp [width, family, test, choice]
  | succ n =>
    let b := (choice P w (n+1)).getD false
    let f : (Fin n → Bool) → (Fin (n+1) → Bool) := fun y => Fin.cons b y
    have inj : Function.Injective f := by
      intro x y h
      funext i
      simpa [f] using congrFun h i.succ
    have sub : Finset.univ.image f ⊆
        Finset.univ.filter (fun z : Fin (n+1) → Bool => family P w (ofFn z)) := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold family test
      rw [length_ofFn, ofFn_succ]
      simp [f, b, getD_eq_getElem?_getD]
      cases choice P w (n+1) <;> rfl
    have h := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at h
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by simpa [width] using h)

private theorem correct {T : Tree} (hp : ∀ s, Live T s ↔ ∀ n, P s n = true)
    (hw : Live T w) {x : RealCode} (hx : Path (family P w) x) :
    Live T (w ++ [x 0]) := by
  by_contra bad
  have good : ∀ n, P (w ++ [!x 0]) n = true := by
    apply (hp _).mp
    rcases hw.branch with h | h <;> cases hb : x 0 <;> simp_all
  rw [hp] at bad
  push Not at bad
  obtain ⟨n, hn⟩ := bad
  have ne (m : ℕ) : choice P w m ≠ some (x 0) := by
    induction m with
    | zero => simp [choice]
    | succ m ih =>
      rw [choice]
      cases he : choice P w m with
      | some c => rw [he] at ih; exact ih
      | none =>
        have h := good m
        cases hb : x 0 <;> cases h₀ : P (w ++ [false]) m <;>
          cases h₁ : P (w ++ [true]) m <;> simp_all
  have ok := hx (n+1)
  have hd : (seg x (n+1)).getD 0 false = x 0 := by
    simp [getD_eq_getElem?_getD, seg]
  simp only [family, test, hd, seg_length, beq_iff_eq, choice] at ok
  have e := ne n
  cases he : choice P w n with
  | some c => rw [he] at ok e; exact e (congrArg some ok)
  | none =>
    have h := good n
    rw [he] at ok
    cases hb : x 0 <;> rw [hb] at hn h ok <;> simp_all

private theorem computable_choice (hp : Computable₂ P) : Computable₂ (choice P) := by
  let step (p : Word × ℕ) (q : ℕ × Option Bool) :=
    q.2 <|> cond (P (p.1 ++ [false]) q.1)
      (cond (P (p.1 ++ [true]) q.1) none (some false)) (some true)
  have child (b : Bool) : Computable
      (fun v : (Word × ℕ) × (ℕ × Option Bool) => P (v.1.1 ++ [b]) v.2.1) :=
    hp.comp (Computable.list_append.comp (Computable.fst.comp .fst) (.const [b]))
      (Computable.fst.comp .snd)
  have hs : Computable₂ step :=
    (Primrec.option_orElse.to_comp.comp (Computable.snd.comp .snd)
      (Computable.cond (child false)
        (Computable.cond (child true) (.const none) (.const (some false)))
        (.const (some true)))).to₂
  apply (Computable.nat_rec Computable.snd (Computable.const none) hs).of_eq
  rintro ⟨v,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [step, choice] at *
    rw [ih]

private def codes (i j : ℕ) : Bool := test P (Search.word i) (Search.word j)

private theorem computable_codes (hp : Computable₂ P) : Computable₂ (codes P) := by
  have wd := Search.pr_word.to_comp
  have hd : Computable (fun p : ℕ × ℕ => (Search.word p.2).getD 0 false) :=
    (Primrec.list_getD false).to_comp.comp (wd.comp .snd) (.const 0)
  have hc := (computable_choice P hp).comp (wd.comp (Computable.fst (β := ℕ)))
    (Computable.list_length.comp (wd.comp .snd))
  exact ((Primrec.dom_bool₂ (fun a b => a == b)).to_comp.comp
    (Primrec.option_getD.to_comp.comp hc hd) hd).to₂

/-- Countably many uniformly computable trees of measure at least one half can
encode a path through any given infinite computable tree. Only the first bits
of the selected paths are needed. -/
theorem encode_path {z : RealCode} (hz : computes ∅ z) (ht : Closed (unpack z))
    (hi : InfiniteTree (unpack z)) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i n, 2^n ≤ 2 * width (unpack (c i)) n) ∧
      ∀ (O : Tapes) (Y : ℕ → RealCode), computes O (fun i => Y i 0) →
        (∀ i, Path (unpack (c i)) (Y i)) → ∃ x, computes O x ∧ Path (unpack z) x := by
  obtain ⟨p, h, he⟩ := level_test hz ht
  have eq (i : ℕ) : unpack (codes p i) = family p (Search.word i) := by
    funext v
    simp [unpack, codes, family]
  refine ⟨codes p, computable_codes p h, fun i => by rw [eq]; exact closed p _,
    fun i n => by rw [eq]; exact half p _ n, ?_⟩
  intro O Y hy hY
  apply path_of_choices ht hi hy
  intro s hs
  apply correct p s he hs (x := Y (encode s))
  simpa only [eq, Search.word_encode] using hY (encode s)

end Positive_Trees.ChoiceTree
