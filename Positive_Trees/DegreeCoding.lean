module

public import Positive_Trees.DegreeDefs
public import Positive_Trees.FairMeasure
public import Positive_Trees.Relative
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace Positive_Trees

open Encodable Fair List MeasureTheory Nat.Partrec Nat.Partrec.Code

namespace DegreeCoding

def first (n : ℕ) : Word := seg (fun k => decide (k = n)) (n+1)

private theorem first_prim : Primrec first := by
  apply (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    (Primrec.eq.comp .snd .fst).decide.to₂).of_eq
  intro n
  apply List.ext_getElem
  · simp [first]
  · intro i hi hj
    simp [first, seg, -List.ofFn_succ]

def valid (a : Code) (r i : ℕ) (w : Word) : Prop :=
  ∀ p < w.length, ¬(evaln w.length a (Nat.pair i p) = some (encode true) ∧
    first (r + p.unpair.1) <+: w)

theorem valid_prim (a : Code) (r : ℕ) : PrimrecRel (valid a r) := by
  have pref : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  have step : PrimrecRel (fun p (q : ℕ × Word) =>
      ¬(evaln q.2.length a (Nat.pair q.1 p) = some (encode true) ∧
        first (r + p.unpair.1) <+: q.2)) := by
    have w : Primrec (fun z : ℕ × ℕ × Word => z.2.2) := Primrec.snd.comp .snd
    have he := primrec_evaln.comp (((Primrec.list_length.comp w).pair (.const a)).pair
      (Primrec₂.natPair.comp (Primrec.fst.comp .snd) .fst))
    exact ((Primrec.eq.comp he (.const (some (encode true)))).and
      (pref.comp (first_prim.comp (Primrec.nat_add.comp (.const r)
        (Primrec.fst.comp (Primrec.unpair.comp .fst)))) w)).not
  apply (step.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id).primrecRel.of_eq
  simp [valid]

theorem valid_closed (a : Code) (r i : ℕ) : Closed (valid a r i) := by
  intro u v h hv p hp
  rintro ⟨he, hpre⟩
  exact hv p (hp.trans_le h.length_le) ⟨evaln_mono h.length_le he, hpre.trans h⟩

private theorem valid_path (a : Code) (r i : ℕ) (x : RealCode) :
    Path (valid a r i) x ↔
      ∀ p, encode true ∈ eval a (Nat.pair i p) → x ∉ cylinder (first (r + p.unpair.1)) := by
  constructor
  · intro hx p hp hc
    obtain ⟨t, ht⟩ := evaln_complete.mp hp
    let w := first (r + p.unpair.1)
    let n := t + p + w.length + 1
    have hw : seg x w.length = w := hc
    have hpre : w <+: seg x n := by
      have h := seg_mono x (show w.length ≤ n by unfold n; omega)
      rwa [hw] at h
    exact hx n p (by rw [seg_length]; unfold n; omega)
      ⟨evaln_mono (by rw [seg_length]; unfold n; omega) ht, hpre⟩
  · intro hx n p _
    rintro ⟨he, hp⟩
    exact hx p (evaln_sound he) (cyl_anti hp (mem_seg.mpr rfl))

def zeros : RealCode := fun _ => false

private theorem first_iff {x : RealCode} {n : ℕ} :
    x ∈ cylinder (first n) ↔ x n = true ∧ ∀ k < n, x k = false := by
  rw [first, mem_seg, seg_eq_iff]
  constructor
  · intro h
    refine ⟨by simpa using h n (by omega), fun k hk => ?_⟩
    simpa [hk.ne] using h k (by omega)
  · rintro ⟨hn, h⟩ k hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · simp [hn]
    · simp [hlt.ne, h k hlt]

private theorem first_unique {x : RealCode} {n m : ℕ}
    (hn : x ∈ cylinder (first n)) (hm : x ∈ cylinder (first m)) : n = m := by
  obtain ⟨hn, ha⟩ := first_iff.mp hn
  obtain ⟨hm, hb⟩ := first_iff.mp hm
  rcases lt_trichotomy n m with h | h | h
  · exact (Bool.false_ne_true ((hb n h).symm.trans hn)).elim
  · exact h
  · exact (Bool.false_ne_true ((ha m h).symm.trans hm)).elim

private theorem first_sub {r j : ℕ} :
    cylinder (first (r+j)) ⊆ cylinder (seg zeros r) := by
  intro x hx
  exact mem_seg.mpr (seg_ext fun k hk => (first_iff.mp hx).2 k (by omega))

theorem outside (a : Code) (r i : ℕ) :
    (cylinder (seg zeros r))ᶜ ⊆ {x | Path (valid a r i) x} :=
  fun x hx => (valid_path a r i x).mpr fun _ _ hc => hx (first_sub hc)

theorem covered {a : Code} {r i : ℕ}
    (h : ∀ j, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s))) :
    {x | Path (valid a r i) x} ⊆ (cylinder (seg zeros r))ᶜ ∪ {zeros} := by
  intro x hx
  by_cases hc : x ∈ cylinder (seg zeros r)
  · right
    change x = zeros
    by_contra hne
    have hex : ∃ k, x k = true := by
      by_contra! h
      exact hne (funext fun k => Bool.eq_false_iff.mpr (h k))
    let k := Nat.find hex
    have hk : x ∈ cylinder (first k) :=
      first_iff.mpr ⟨Nat.find_spec hex, fun _ hk => Bool.eq_false_iff.mpr (Nat.find_min hex hk)⟩
    have hr : r ≤ k := by
      by_contra! hlt
      have he : x k = false := seg_eq_iff.mp (mem_seg.mp hc) k hlt
      exact Bool.false_ne_true (he.symm.trans (first_iff.mp hk).1)
    obtain ⟨s, hs⟩ := h (k-r)
    apply (valid_path a r i x).mp hx _ hs
    simpa only [Nat.unpair_pair, Nat.add_sub_of_le hr] using hk
  · exact Or.inl hc

private theorem extra {a : Code} {r i j : ℕ}
    (h : ∀ s, encode true ∉ eval a (Nat.pair i (Nat.pair j s))) :
    cylinder (first (r+j)) ⊆ {x | Path (valid a r i) x} := by
  intro x hx
  refine (valid_path a r i x).mpr fun p hp h' => ?_
  have he := Nat.add_left_cancel (first_unique hx h')
  apply h p.unpair.2
  rwa [he, Nat.pair_unpair]

theorem mass (a : Code) (r i : ℕ) :
    1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (valid a r i) x} ∧
    (μ.real {x | Path (valid a r i) x} = 1 - 1 / ((2^r : ℕ) : ℝ) ↔
      ∀ j, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s))) := by
  have he : μ.real (cylinder (seg zeros r))ᶜ = 1 - 1 / ((2^r : ℕ) : ℝ) := by
    rw [probReal_compl_eq_one_sub (cylinder_clopen _).isClosed.measurableSet, cylinder_mass]
    simp
  have hle := measureReal_mono (μ := μ) (outside a r i) (measure_ne_top μ _)
  rw [← he]
  refine ⟨hle, ?_, ?_⟩
  · intro h j
    by_contra! hn
    have hs := measureReal_mono (μ := μ) (Set.union_subset (outside a r i)
      (extra (r := r) hn)) (measure_ne_top μ _)
    have dis : Disjoint (cylinder (seg zeros r))ᶜ (cylinder (first (r+j))) :=
      Set.disjoint_left.mpr fun _ hx hy => hx (first_sub hy)
    rw [measureReal_union dis (cylinder_clopen _).isClosed.measurableSet, cylinder_mass, h] at hs
    exact (lt_add_of_pos_right _ (by positivity)).not_ge hs
  · intro hw
    refine le_antisymm ?_ hle
    have hs := measureReal_mono (μ := μ) (covered (r := r) hw) (measure_ne_top μ _)
    exact hs.trans ((measureReal_union_le _ _).trans (by simp [Measure.real]))

end DegreeCoding

theorem pi02_eval {P : RealCode} (hp : IsPi02 P) :
    ∃ a : Code, ∀ i, P i = true ↔ ∀ j, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s)) := by
  obtain ⟨R, hR, he⟩ := hp
  have h : Computable (fun n : ℕ =>
      R n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
    hR.comp ((Primrec.fst.comp Primrec.unpair).pair
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
  obtain ⟨a, ha⟩ := exists_code.mp (Partrec.nat_iff.mp (Computable.encode_iff.mpr h).partrec)
  have ht (b : Bool) : 1 = encode b ↔ b = true := by cases b <;> simp
  exact ⟨a, fun i => by simp [he, ha, ht]⟩

open DegreeCoding in
/-- Any Π⁰₂ set can be coded by the rows attaining the dyadic lower bound. -/
theorem code_endpoint_rows (r : ℕ) {Z : RealCode} (hZ : IsPi02 Z) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / ((2^r : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / ((2^r : ℕ) : ℝ) ↔ Z j = true) := by
  classical
  obtain ⟨a, he⟩ := pi02_eval hZ
  let c (i k : ℕ) := decide (valid a r i (Search.word k))
  have hc : Computable₂ c :=
    ((valid_prim a r).comp .fst (Search.pr_word.comp .snd)).decide.to_comp
  have eq (i) : unpack (c i) = valid a r i := by
    funext w
    simp [unpack, c]
  refine ⟨c, hc, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [eq]
    exact valid_closed a r j
  · rw [eq]
    exact (mass a r j).1
  · rw [eq, (mass a r j).2, he]

end Positive_Trees
