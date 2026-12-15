module

public import Mathlib.Computability.PartrecCode
public import Positive_Trees.EffectivePath
public import Positive_Trees.DensityBridge

@[expose] public section

namespace Positive_Trees.Diagonal

open Encodable Denumerable Nat.Partrec Nat.Partrec.Code

def hit (e : ℕ) (w : Word) : Prop :=
  ∀ i < e+3, evaln w.length (ofNat Code e) i = some (encode (w.getD i false))

instance (e : ℕ) (w : Word) : Decidable (hit e w) := by
  unfold hit
  infer_instance

def pass (k : ℕ) (w : Word) : Bool := decide (∀ e < k, ¬hit e w)

def test (w : Word) : Bool := pass w.length w

theorem hit_primrec : PrimrecRel hit := by
  have hi : PrimrecRel (fun i (p : ℕ × Word) =>
      evaln p.2.length (ofNat Code p.1) i = some (encode (p.2.getD i false))) :=
    Primrec.eq.comp
      (primrec_evaln.comp (((Primrec.list_length.comp (Primrec.snd.comp .snd)).pair
        ((Primrec.ofNat Code).comp (Primrec.fst.comp .snd))).pair .fst))
      (Primrec.option_some.comp (Primrec.encode.comp
        ((Primrec.list_getD false).comp (Primrec.snd.comp .snd) .fst)))
  have h := hi.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.nat_add.comp .fst (.const 3))) (Primrec.id (α := ℕ × Word))
  exact h.of_eq (fun p => by simp [hit])

theorem test_primrec : Primrec test := by
  have h : PrimrecPred (fun w : Word => ∀ e < w.length, ¬hit e w) :=
    (hit_primrec.not.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length)
      Primrec.id).of_eq (by simp)
  exact h.decide

def code (n : ℕ) : Bool := test ((Encodable.decode n : Option Word).getD [])

theorem code_primrec : Primrec code :=
  test_primrec.comp (Primrec.option_getD.comp .decode (.const ([] : Word)))

theorem code_computes : computes ∅ code := by
  have h : Primrec (fun n => (code n).toNat) :=
    (Primrec.encode.comp code_primrec).of_eq fun n => by cases code n <;> rfl
  exact Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec (Primrec.nat_iff.mp h))

theorem unpack_code (w : Word) : unpack code w ↔ test w = true := by
  simp [unpack, code, encodek]

theorem hit_bound {e : ℕ} {w : Word} (h : hit e w) : e+3 ≤ w.length :=
  evaln_bound (h (e+2) (by omega))

theorem hit_extend {e : ℕ} {w : Word} (h : hit e w) (v : Word) : hit e (w ++ v) := by
  intro i hi
  have hl := Nat.lt_of_lt_of_le hi (hit_bound h)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]
  exact evaln_mono (by simp) (h i hi)

theorem code_closed : Closed (unpack code) := by
  rintro x _ ⟨y, rfl⟩ h
  simp only [unpack_code, test, pass, decide_eq_true_eq] at h ⊢
  exact fun e he hx => h e (by simp; omega) (hit_extend hx y)

theorem eval_stage {c : Code} {x : RealCode} (hc : eval c = tape x) (k : ℕ) :
    ∃ n, ∀ i < k, evaln n c i = some (x i).toNat := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    have h : (x k).toNat ∈ eval c k := by simp [hc, tape]
    obtain ⟨m, hm⟩ := evaln_complete.mp h
    refine ⟨max n m, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact evaln_mono (le_max_right _ _) hm
    · exact evaln_mono (le_max_left _ _) (hn i hlt)

theorem no_computable_path (x : RealCode) (hx : computes ∅ x) : ¬Path (unpack code) x := by
  have hp : Nat.Partrec (tape x) :=
    Nat.RecursiveIn.partrec_of_oracle (fun _ h => False.elim h) hx
  obtain ⟨c, hc⟩ := exists_code.mp hp
  obtain ⟨n, hn⟩ := eval_stage hc (encode c + 3)
  intro path
  have h := path n
  simp only [unpack_code, test, pass, decide_eq_true_eq] at h
  have hl : encode c + 3 ≤ n := evaln_bound (hn (encode c+2) (by omega))
  apply h (encode c) (by rw [seg_length]; omega)
  intro i hi
  rw [seg_length, ofNat_encode, hn i hi]
  have hi' : i < n := by omega
  simp [seg, List.getD_eq_getElem?_getD, hi']
  cases x i <;> rfl

theorem hit_take {e : ℕ} {w v : Word} (hw : hit e w) (hv : hit e v)
    (hl : w.length = v.length) : w.take (e+3) = v.take (e+3) := by
  have h₁ := hit_bound hw
  have h₂ := hit_bound hv
  apply List.ext_getElem (by simp [hl])
  intro i hi hi'
  rw [List.length_take] at hi hi'
  have hi₀ : i < e+3 := by omega
  have h := hw i hi₀
  rw [hl, hv i hi₀] at h
  have he := Encodable.encode_injective (Option.some.inj h)
  rw [List.getElem_take, List.getElem_take]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < w.length by omega),
    List.getElem?_eq_getElem (show i < v.length by omega)] using he.symm

open Density in
theorem hit_count (e n : ℕ) :
    2^(e+3) * count (fun w => decide (hit e w)) [] n ≤ 2^n := by
  let S := levelWords (hit e) n
  rw [count_eq_width]
  simp only [List.nil_append, decide_eq_true_eq, ← card_levelWords]
  change 2^(e+3) * S.card ≤ 2^n
  by_cases hs : S.Nonempty
  · obtain ⟨w, hw⟩ := hs
    obtain ⟨hh, hl⟩ := mem_levelWords.mp hw
    have he : e+3 ≤ n := hl ▸ hit_bound hh
    have hcard : S.card ≤ (levelWords (fun _ => True) (n-(e+3))).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.drop (e+3))
      · intro x hx
        have h := (mem_levelWords.mp hx).2
        exact mem_levelWords.mpr ⟨trivial, by simp [h]⟩
      · intro x hx y hy hdrop
        obtain ⟨hx₁,hx₂⟩ := mem_levelWords.mp hx
        obtain ⟨hy₁,hy₂⟩ := mem_levelWords.mp hy
        have ht := hit_take hx₁ hy₁ (hx₂.trans hy₂.symm)
        calc
          x = x.take (e+3) ++ x.drop (e+3) := (List.take_append_drop _ _).symm
          _ = y.take (e+3) ++ y.drop (e+3) := congrArg₂ List.append ht hdrop
          _ = y := List.take_append_drop _ _
    apply Nat.le_trans (Nat.mul_le_mul_left _ hcard)
    rw [card_levelWords]
    simp [width, ← Nat.pow_add, Nat.add_sub_of_le he]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem test_bound : Density.ThreeQuarters test :=
  Density.geometric_union pass (fun e w => decide (hit e w))
    (by intro k w; simp [pass]) hit_count

theorem code_bound (n : ℕ) : 3 * 2^n ≤ 4 * width (unpack code) n := by
  have h := test_bound n
  have he : unpack code = (fun x => test x = true) :=
    funext fun x => propext (unpack_code x)
  rw [he]
  simpa only [Density.count_eq_width, List.nil_append] using h

theorem code_positive : Positive (unpack code) := by
  refine ⟨2, fun n => ?_⟩
  have := code_bound n
  omega

/-- There is a computable binary tree containing at least three quarters of every level
and having no computable path. -/
theorem witness :
    ∃ z, computes ∅ z ∧ Closed (unpack z) ∧ Positive (unpack z) ∧
      (∀ n : ℕ, 3 * 2^n ≤ 4 * width (unpack z) n) ∧
      ∀ x, computes ∅ x → ¬Path (unpack z) x :=
  ⟨code, code_computes, code_closed, code_positive, code_bound, no_computable_path⟩

theorem no_computable_perfect (r : RealCode) (hr : computes ∅ r) :
    ¬PerfectInside (unpack code) (unpack r) := by
  rintro ⟨sub, hp⟩
  obtain ⟨x, hx, path⟩ := effective_path_of_perfect hr hp
  exact no_computable_path x hx (fun n => sub _ (path n))

end Positive_Trees.Diagonal
