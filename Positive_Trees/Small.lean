module

public import Mathlib.Computability.PartrecCode
public import Positive_Trees.DensityBridge
public import Positive_Trees.EffectivePath

@[expose] public section

namespace Positive_Trees.Small

open Encodable Denumerable Nat.Partrec Nat.Partrec.Code

abbrev Trace := ℕ × List Word

def report (e n : ℕ) : Trace :=
  ((evaln n (ofNat Code e) e).bind (Encodable.decode (α := Trace))).getD (0, [])

theorem report_primrec : Primrec₂ report := by
  have he : Primrec (fun p : ℕ × ℕ => evaln p.2 (ofNat Code p.1) p.1) :=
    primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair .fst)
  exact Primrec.option_getD.comp ((Primrec.option_bind₁ Primrec.decode).comp he)
    (.const ((0, []) : Trace))

def Valid (e : ℕ) (a : Trace) : Prop :=
  (∀ v ∈ a.2, v.length = a.1) ∧ 2^(e+3) * a.2.length ≤ 2^a.1

instance (e : ℕ) (a : Trace) : Decidable (Valid e a) := by unfold Valid; infer_instance

theorem valid_primrec : PrimrecRel Valid := by
  have hlen : PrimrecRel (fun (v : Word) (n : ℕ) => v.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) .snd
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact PrimrecPred.and
    (hlen.forall_mem_list.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd))
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp
        (hpow.comp (.const 2) (Primrec.nat_add.comp .fst (.const 3)))
        (Primrec.list_length.comp (Primrec.snd.comp .snd)))
      (hpow.comp (.const 2) (Primrec.fst.comp .snd)))

def hit (e : ℕ) (w : Word) : Prop :=
  let a := report e w.length
  Valid e a ∧ a.1 ≤ w.length ∧ w.take a.1 ∈ a.2

instance (e : ℕ) (w : Word) : Decidable (hit e w) := by unfold hit; infer_instance

theorem hit_primrec : PrimrecRel hit := by
  have hm : PrimrecRel (fun (ws : List Word) (v : Word) => v ∈ ws) :=
    (Primrec.eq.exists_mem_list).of_eq (by simp)
  have hl : Primrec (fun p : ℕ × Word => p.2.length) := Primrec.list_length.comp .snd
  have hr := report_primrec.comp Primrec.fst hl
  exact PrimrecPred.and (valid_primrec.comp .fst hr) (PrimrecPred.and
    (Primrec.nat_le.comp (Primrec.fst.comp hr) hl)
    (hm.comp (Primrec.snd.comp hr) (Primrec.list_take.comp (Primrec.fst.comp hr) .snd)))

def pass (k : ℕ) (w : Word) : Bool := decide (∀ e < k, ¬hit e w)

def test (w : Word) : Bool := pass w.length w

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

theorem report_stable {e : ℕ} {w : Word} (h : hit e w) (n : ℕ) (hn : w.length ≤ n) :
    report e n = report e w.length := by
  unfold hit report at h
  unfold report
  cases he : evaln w.length (ofNat Code e) e with
  | none => simp [he] at h
  | some v =>
    have hm : evaln n (ofNat Code e) e = some v := evaln_mono hn he
    rw [hm]

theorem hit_extend {e : ℕ} {w : Word} (h : hit e w) (v : Word) : hit e (w ++ v) := by
  have hr := report_stable h (w ++ v).length (by simp)
  unfold hit
  rw [hr]
  refine ⟨h.1, h.2.1.trans (by simp), ?_⟩
  rw [List.take_append_of_le_length h.2.1]
  exact h.2.2

theorem code_closed : Closed (unpack code) := by
  rintro x _ ⟨y, rfl⟩ h
  simp only [unpack_code, test, pass, decide_eq_true_eq] at h ⊢
  exact fun e he hx => h e (by simp; omega) (hit_extend hx y)

open Density in
theorem hit_count (e n : ℕ) :
    2^(e+3) * count (fun w => decide (hit e w)) [] n ≤ 2^n := by
  let S := levelWords (hit e) n
  let a := report e n
  rw [count_eq_width]
  simp only [List.nil_append, decide_eq_true_eq, ← card_levelWords]
  change 2^(e+3) * S.card ≤ 2^n
  have spec (w) (hw : w ∈ S) :
      Valid e a ∧ a.1 ≤ n ∧ w.take a.1 ∈ a.2 ∧ w.length = n := by
    obtain ⟨hh, hl⟩ := mem_levelWords.mp hw
    unfold hit at hh
    rw [hl] at hh
    exact ⟨hh.1, hh.2.1, hh.2.2, hl⟩
  by_cases hs : S.Nonempty
  · obtain ⟨w, hw⟩ := hs
    obtain ⟨hv, hl, _, _⟩ := spec w hw
    let U := levelWords (fun _ => True) (n-a.1)
    have hcard : S.card ≤ (a.2.toFinset ×ˢ U).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x.take a.1, x.drop a.1))
      · intro x hx
        obtain ⟨_, _, ht, hlen⟩ := spec x hx
        exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ht,
          mem_levelWords.mpr ⟨trivial, by simp [hlen]⟩⟩
      · intro x _ y _ he
        simpa using congrArg (fun p : Word × Word => p.1 ++ p.2) he
    rw [Finset.card_product] at hcard
    have hu : U.card = 2^(n-a.1) := by simp [U, card_levelWords, width]
    rw [hu] at hcard
    apply Nat.le_trans (Nat.mul_le_mul_left _ hcard)
    rw [← Nat.mul_assoc]
    have hm := Nat.le_trans
      (Nat.mul_le_mul_left (2^(e+3)) (List.toFinset_card_le a.2)) hv.2
    apply Nat.le_trans (Nat.mul_le_mul_right _ hm)
    rw [← Nat.pow_add, Nat.add_sub_of_le hl]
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

theorem self_report {f : ℕ → Trace} (hf : Computable f) :
    ∃ e k, ∀ n ≥ k, report e n = f e := by
  have hp : Nat.Partrec (fun n => Part.some (encode (f n))) :=
    Partrec.nat_iff.mp (Computable.encode_iff.mpr hf).partrec
  obtain ⟨c, hc⟩ := exists_code.mp hp
  have he : encode (f (encode c)) ∈ eval c (encode c) := by simp [hc]
  obtain ⟨k, hk⟩ := evaln_complete.mp he
  refine ⟨encode c, k, fun n hn => ?_⟩
  have hn' : evaln n c (encode c) = some (encode (f (encode c))) := evaln_mono hn hk
  rw [report, ofNat_encode, hn', Option.bind_some, encodek]
  rfl

/-- For any computable sequence of lists of equal-length words with relative size at
most `2^(-e-3)` at index `e`, some list contains no prefix of any path in this tree. -/
theorem avoid {f : ℕ → ℕ × List Word} (hf : Computable f)
    (hs : ∀ e, (∀ w ∈ (f e).2, w.length = (f e).1) ∧
      2^(e+3) * (f e).2.length ≤ 2^(f e).1) :
    ∃ e, ∀ x, Path (unpack code) x → seg x (f e).1 ∉ (f e).2 := by
  obtain ⟨e, k, hk⟩ := self_report hf
  refine ⟨e, fun x path hm => ?_⟩
  let n := k + e + 1 + (f e).1
  have hn : k ≤ n := by unfold n; omega
  have hl : (f e).1 ≤ n := by unfold n; omega
  have h := path n
  simp only [unpack_code, test, pass, decide_eq_true_eq] at h
  apply h e (by rw [seg_length]; unfold n; omega)
  unfold hit
  rw [seg_length, hk n hn]
  refine ⟨hs e, hl, ?_⟩
  obtain ⟨l, hseg⟩ := seg_mono x hl
  rw [← hseg, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  exact hm

theorem seg_computable {x : RealCode} (hx : computes ∅ x) : Computable (seg x) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × Word) => p.2 ++ [x p.1]) :=
    (Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
      (((computes_empty_iff x).mp hx).comp (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const ([] : Word)) hs).of_eq
  intro n
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have he : seg x (n+1) = seg x n ++ [x n] := by
      unfold seg
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    exact (congrArg (fun w : Word => w ++ [x n]) ih).trans he.symm

theorem no_computable_path (x : RealCode) (hx : computes ∅ x) : ¬Path (unpack code) x := by
  let f : ℕ → Trace := fun e => (e+3, [seg x (e+3)])
  have hadd : Computable (fun e : ℕ => e+3) :=
    (Primrec.nat_add.comp .id (.const 3)).to_comp
  have hf : Computable f :=
    hadd.pair (Primrec.list_cons.to_comp.comp ((seg_computable hx).comp hadd) (.const []))
  obtain ⟨e, he⟩ := avoid hf (by simp [f])
  exact fun path => he x path (by simp [f])

theorem no_computable_perfect (r : RealCode) (hr : computes ∅ r) :
    ¬PerfectInside (unpack code) (unpack r) := by
  rintro ⟨sub, hp⟩
  obtain ⟨x, hx, path⟩ := effective_path_of_perfect hr hp
  exact no_computable_path x hx (fun n => sub _ (path n))

end Positive_Trees.Small
