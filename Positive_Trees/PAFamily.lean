module

public import Positive_Trees.Comparison
public import Positive_Trees.PADefs
public import Positive_Trees.Relative

@[expose] public section

namespace Positive_Trees

namespace DNCFamily

open Denumerable Nat.Partrec Nat.Partrec.Code

/-- Read the first `m` bits, most significant first. -/
private def block (x : RealCode) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.bit (x m) (block x m)

private theorem block_lt (x : RealCode) (m : ℕ) : block x m < 2^m := by
  induction m with
  | zero => simp [block]
  | succ m ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem block_bit (x : RealCode) {i m : ℕ} (hi : i < m) :
    (block x m).testBit i = x (m - 1 - i) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [block]
    | succ i =>
      rw [block, Nat.testBit_succ, Nat.bit_div_two, ih (by omega)]
      congr 1
      omega

private theorem block_eq {x y : RealCode} {m : ℕ} :
    block x m = block y m ↔ ∀ i < m, x i = y i := by
  constructor
  · intro h i hi
    have hk : m - 1 - i < m := by omega
    have hb := congrArg (fun a => Nat.testBit a (m - 1 - i)) h
    simpa only [block_bit x hk, block_bit y hk, show m - 1 - (m - 1 - i) = i by omega] using hb
  · intro h
    induction m with
    | zero => rfl
    | succ m ih => rw [block, block, ih (fun i hi => h i (by omega)), h m (by omega)]

private def digits (m v i : ℕ) : Bool :=
  decide (i < m) && v.testBit (m - 1 - i)

private theorem block_digits {m v : ℕ} (hv : v < 2^m) : block (digits m v) m = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · rw [block_bit _ hi]
    simp [digits, show m - 1 - i < m by omega, show m - 1 - (m - 1 - i) = i by omega]
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow ((block_lt _ _).trans_le h), Nat.testBit_lt_two_pow (hv.trans_le h)]

private def value (m : ℕ) (w : Word) := block (fun i => w.getD i false) m

private theorem value_prim (m : ℕ) : Primrec (value m) := by
  induction m with
  | zero => exact .const 0
  | succ m ih =>
    apply (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) ih)
      ((Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp .id (.const m)))).of_eq
    intro w
    exact (Nat.bit_val _ _).symm

private theorem block_total {O : Tapes} {g : RealCode} (hg : computes O g) (m : ℕ) :
    Total O (fun e => block (row g e) m) := by
  induction m with
  | zero => exact .const 0
  | succ m ih =>
    have ht : Total O (fun j => (g j).toNat) := hg
    have hr := ht.comp ((Total.prim .id).pair (.const m))
    have hp : Primrec (fun j : ℕ => 2 * j.unpair.1 + j.unpair.2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .unpair))
        (Primrec.snd.comp .unpair)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (ih.pair hr))
    intro e
    simp only [Nat.unpair_pair, block, Nat.bit_val, row, id_eq]

private theorem digits_prim (m : ℕ) : Primrec₂ (digits m) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have bit : PrimrecPred (fun p : ℕ × ℕ => p.1 / 2^(m - 1 - p.2) % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp .fst
      (pow.comp (.const 2) (Primrec.nat_sub.comp (.const (m - 1)) .snd))) (.const 2)) (.const 1)
  apply (Primrec.and.comp (Primrec.nat_lt.comp .snd (.const m)).decide bit.decide).to₂.of_eq
  intro v i
  simp only [digits, Nat.testBit_eq_decide_div_mod_eq]

private def table (m : ℕ) (f : ℕ → ℕ) (j : ℕ) : Bool := digits m (f j.unpair.1) j.unpair.2

private theorem computes_table {O : Tapes} {f : ℕ → ℕ} (hf : Total O f) (m : ℕ) :
    computes O (table m f) := by
  have hp := (Primrec.dom_bool Bool.toNat).comp ((digits_prim m).comp
    (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((hf.comp .left).pair .right))
  intro j
  simp only [Nat.unpair_pair, tape, table]

/- At level n we use only n steps of the diagonal computation. The length
guard ensures that the value cannot change once a word has been rejected. -/
private def reject (m e : ℕ) (w : Word) : Prop :=
  m ≤ w.length ∧ evaln w.length (ofNat Code e) e = some (value m w)

private instance (m e : ℕ) (w : Word) : Decidable (reject m e w) := by
  unfold reject
  infer_instance

private def codes (m e j : ℕ) : Bool := decide (¬reject m e (Search.word j))

private theorem uniform (m : ℕ) : Computable₂ (codes m) := by
  have hl : Primrec (fun p : ℕ × Word => p.2.length) := Primrec.list_length.comp .snd
  have hr : PrimrecRel (reject m) :=
    (Primrec.nat_le.comp (.const m) hl).and (Primrec.eq.comp
      (primrec_evaln.comp ((hl.pair ((Primrec.ofNat Code).comp .fst)).pair .fst))
      (Primrec.option_some.comp ((value_prim m).comp .snd)))
  exact (hr.not.comp .fst (Search.pr_word.comp .snd)).decide.to_comp

private theorem mem (m e : ℕ) (w : Word) :
    unpack (codes m e) w ↔ ¬reject m e w := by
  simp [unpack, codes]

private theorem closed (m e : ℕ) : Closed (unpack (codes m e)) := by
  intro s t h ht
  rw [mem] at ht ⊢
  rintro ⟨hl, he⟩
  have hv : value m s = value m t := by
    apply block_eq.mpr
    intro i hi
    have hs := hi.trans_le hl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
      List.getElem?_eq_getElem (hs.trans_le h.length_le), h.getElem hs]
  rw [hv] at he
  exact ht ⟨hl.trans h.length_le, evaln_mono h.length_le he⟩

private theorem path_iff (m e : ℕ) (x : RealCode) :
    Path (unpack (codes m e)) x ↔ block x m ∉ eval (ofNat Code e) e := by
  have hv (n : ℕ) (h : m ≤ n) : value m (seg x n) = block x m := by
    apply block_eq.mpr
    intro i hi
    simp [seg, List.getD_eq_getElem?_getD, hi.trans_le h]
  simp only [Path, mem, reject, seg_length]
  constructor
  · intro hp he
    obtain ⟨k, hk⟩ := evaln_complete.mp he
    apply hp (max m k)
    rw [hv _ (le_max_left _ _)]
    exact ⟨le_max_left _ _, evaln_mono (le_max_right _ _) hk⟩
  · rintro he n ⟨hn, h⟩
    rw [hv _ hn] at h
    exact he (evaln_sound h)

private theorem table_iff (m : ℕ) (O : Tapes) :
    (∃ g, computes O g ∧ ∀ i, Path (unpack (codes m i)) (row g i)) ↔
      ∃ f, Total O f ∧ FiniteDNC (2^m) f := by
  constructor
  · rintro ⟨g, hg, hp⟩
    exact ⟨_, block_total hg m, fun _ => block_lt _ _, fun i => (path_iff _ _ _).mp (hp i)⟩
  · rintro ⟨f, hf, hlt, hd⟩
    refine ⟨_, computes_table hf m, fun i => ?_⟩
    have hrow : row (table m f) i = digits m (f i) := by
      funext j
      simp [row, table]
    rw [path_iff, hrow, block_digits (hlt i)]
    exact hd i

/- For each level, dropping the common initial block is injective on the
rejected words, so we lose at most one cylinder. -/
private theorem reject_bound (m e n : ℕ) : 2^m * width (reject m e) n ≤ 2^n := by
  let S := levelWords (reject m e) n
  rw [← card_levelWords]
  change 2^m * S.card ≤ 2^n
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz⟩ := hs
    obtain ⟨hz, hl⟩ := mem_levelWords.mp hz
    have hm : m ≤ n := hl ▸ hz.1
    have hcard : S.card ≤ (levelWords (fun _ => True) (n-m)).card := by
      apply Finset.card_le_card_of_injOn (fun w => w.drop m)
      · intro w hw
        exact mem_levelWords.mpr ⟨trivial, by rw [List.length_drop, (mem_levelWords.mp hw).2]⟩
      intro x hx y hy hdrop
      obtain ⟨⟨hx, he⟩, hxl⟩ := mem_levelWords.mp hx
      obtain ⟨⟨hy, hf⟩, hyl⟩ := mem_levelWords.mp hy
      rw [hxl, ← hyl, hf] at he
      have heq : value m y = value m x := Option.some.inj he
      have ht : y.take m = x.take m := by
        apply List.ext_getElem (by simp [hxl, hyl])
        intro i hi _
        have hi' : i < m := by rw [List.length_take] at hi; omega
        simpa [List.getD_eq_getElem?_getD, hi'.trans_le hx, hi'.trans_le hy] using
          block_eq.mp heq i hi'
      exact (List.take_append_drop m x).symm.trans
        ((congrArg₂ List.append ht.symm hdrop).trans (List.take_append_drop m y))
    apply Nat.le_trans (Nat.mul_le_mul_left _ hcard)
    rw [card_levelWords]
    simp [width, ← Nat.pow_add, Nat.add_sub_of_le hm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem bound (m e n : ℕ) :
    (2^m - 1) * 2^n ≤ 2^m * width (unpack (codes m e)) n := by
  have hsum : width (reject m e) n + width (unpack (codes m e)) n = 2^n := by
    rw [show unpack (codes m e) = fun w => ¬reject m e w from
      funext fun w => propext (mem m e w)]
    unfold width
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have he := congrArg (fun a : ℕ => 2^m * a) hsum
  simp only [Nat.mul_add] at he
  rw [Nat.sub_mul, Nat.one_mul]
  have := reject_bound m e n
  omega

end DNCFamily

open DNCFamily in
/-- A single uniformly computable list excluding at most one length-`m`
cylinder per tree. Computing a table of paths is equivalent, oracle by
oracle, to computing a `2^m`-valued diagonally noncomputable function. -/
theorem dnc_family (m : ℕ) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i n, (2^m - 1) * 2^n ≤ 2^m * width (unpack (c i)) n) ∧
      ∀ O : Tapes, (∃ g, computes O g ∧ ∀ i, Path (unpack (c i)) (row g i)) ↔
        ∃ f, Total O f ∧ FiniteDNC (2^m) f :=
  ⟨codes m, uniform m, closed m, bound m, table_iff m⟩

end Positive_Trees
