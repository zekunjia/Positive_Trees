module

public import Positive_Trees.SharpMass
public import Positive_Trees.SharpSearch

@[expose] public section

namespace Positive_Trees.Sharp

open Encodable Fair List MeasureTheory Nat.Partrec Nat.Partrec.Code Packet.Program

theorem supported_child {T : Tree} {w : Word} (hw : supported T w) :
    ∃ b : Bool, supported T (w ++ [b]) := by
  let A (v : Word) := {x | Path T x} ∩ cylinder v
  have sub : A w ⊆ A (w ++ [false]) ∪ A (w ++ [true]) := by
    rintro x ⟨hx, hxw⟩
    have h : x ∈ A (w ++ [x w.length]) := by
      refine ⟨hx, ?_⟩
      change seg x (w ++ [x w.length]).length = _
      rw [List.length_append, List.length_singleton]
      have he : seg x (w.length + 1) = seg x w.length ++ [x w.length] := by
        unfold seg
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [he, show seg x w.length = w from hxw]
    cases e : x w.length with
    | false => exact Or.inl (e ▸ h)
    | true => exact Or.inr (e ▸ h)
  have h := lt_of_lt_of_le hw ((measureReal_mono sub).trans (measureReal_union_le _ _))
  by_contra! hn
  exact h.not_ge (add_nonpos (le_of_not_gt (hn false)) (le_of_not_gt (hn true)))

theorem supported_at {T : Tree} (hp : 0 < μ.real {x | Path T x}) (n : ℕ) :
    ∃ w : Word, w.length = n ∧ supported T w := by
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simpa [supported, cylinder, seg] using hp
  | succ n ih =>
    obtain ⟨w, hl, hw⟩ := ih
    obtain ⟨b, hb⟩ := supported_child hw
    exact ⟨w ++ [b], by simp [hl], hb⟩

private def away (T : Tree) (w : Word) : Tree := fun s => T s ∧ ¬w <+: s

private theorem away_paths (T : Tree) (w : Word) :
    {x | Path (away T w) x} = {x | Path T x} \ cylinder w := by
  ext x
  constructor
  · intro hx
    refine ⟨fun n => (hx n).1, fun hw => (hx w.length).2 ?_⟩
    rw [show seg x w.length = w from hw]
  · rintro ⟨hx, hw⟩ n
    refine ⟨hx n, fun hp => hw ?_⟩
    exact cyl_anti hp (mem_seg.mpr rfl)

private theorem small_iff {T : Tree} (ht : Closed T) (p : ℕ × ℕ) :
    μ.real {x | Path T x} < (p.1 : ℝ) / (p.2 + 1) ↔
      ∃ n : ℕ, (p.2 + 1) * width T n < p.1 * 2^n := by
  have level (n : ℕ) :
      (width T n : ℝ) / 2^n < (p.1 : ℝ) / (p.2 + 1) ↔
        (p.2 + 1) * width T n < p.1 * 2^n := by
    rw [div_lt_div_iff₀ (pow_pos zero_lt_two _) (by positivity), mul_comm _ ((p.2 : ℝ) + 1)]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (measure_ge_of_levels ht fun n =>
      le_of_not_gt fun hl => (hn n).not_gt ((level n).mp hl))
  · rintro ⟨n, hn⟩
    have sub : {x | Path T x} ⊆ {x | T (seg x n)} := fun _ hx => hx n
    have h := measureReal_mono (μ := μ) sub
    rw [level_mass] at h
    exact h.trans_lt ((level n).mpr hn)

/-- At known total mass, a strict upper bound on the mass outside the
cylinder certifies that it carries positive mass. -/
private theorem supported_iff_level {T : Tree} (ht : Closed T) (w : Word) {b : ℕ → ℕ × ℕ}
    (hm : ∀ q : ℝ, q < μ.real {x | Path T x} ↔ ∃ k, q < ((b k).1 : ℝ) / ((b k).2 + 1)) :
    supported T w ↔ ∃ k n : ℕ, ((b k).2 + 1) * width (away T w) n < (b k).1 * 2^n := by
  have hc : Closed (away T w) :=
    fun _ _ hp h => ⟨ht hp h.1, fun hw => h.2 (hw.trans hp)⟩
  have h := measureReal_inter_add_sdiff (μ := μ) (s := {x | Path T x})
    (cylinder_clopen w).isClosed.measurableSet
  have he : supported T w ↔ μ.real {x | Path (away T w) x} < μ.real {x | Path T x} := by
    rw [away_paths, supported]
    constructor <;> intro h' <;> linarith
  rw [he, hm]
  exact exists_congr fun k => small_iff hc (b k)

/-- Until a word is rejected, count it towards the upper bound. -/
private def live (a : Code) (j t : ℕ) : Tree := fun s =>
  evaln t a (Nat.pair j (encode s)) ≠ some (encode false)

private def stage (a : Code) (b : ℕ → ℕ → ℕ × ℕ) (j : ℕ) (w : Word) (t : ℕ) : Prop :=
  ∃ z ∈ List.range t, ((b j z.unpair.1).2 + 1) * width (away (live a j t) w) z.unpair.2 <
    (b j z.unpair.1).1 * 2^z.unpair.2

private theorem stage_prim (a : Code) {b : ℕ → ℕ → ℕ × ℕ} (hb : Primrec₂ b) :
    PrimrecRel (fun (p : ℕ × Word) t => stage a b p.1 p.2 t) := by
  classical
  have pref : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  have step : PrimrecRel (fun (z : ℕ) (p : (ℕ × Word) × ℕ) =>
      ((b p.1.1 z.unpair.1).2 + 1) * width (away (live a p.1.1 p.2) p.1.2) z.unpair.2 <
        (b p.1.1 z.unpair.1).1 * 2^z.unpair.2) := by
    have j : Primrec (fun z : ℕ × (ℕ × Word) × ℕ => z.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp .snd)
    have w : Primrec (fun z : ℕ × (ℕ × Word) × ℕ => z.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp .snd)
    have t : Primrec (fun z : ℕ × (ℕ × Word) × ℕ => z.2.2) := Primrec.snd.comp .snd
    have keep : PrimrecRel (fun s (z : ℕ × (ℕ × Word) × ℕ) =>
        away (live a z.2.1.1 z.2.2) z.2.1.2 s) :=
      (Primrec.eq.comp (primrec_evaln.comp (((t.comp .snd).pair (.const a)).pair
        (Primrec₂.natPair.comp (j.comp .snd) (Primrec.encode.comp .fst))))
        (.const (some (encode false)))).not.and (pref.not.comp (w.comp .snd) .fst)
    have q := hb.comp j (Primrec.fst.comp (Primrec.unpair.comp .fst))
    have levels := words_prim.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst (β := (ℕ × Word) × ℕ))))
    have count := Primrec.list_length.comp (keep.listFilter.comp levels .id)
    apply (Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp q)) count)
      (Primrec.nat_mul.comp (Primrec.fst.comp q)
        (Primrec.list_length.comp levels))).primrecRel.of_eq
    intro n p
    rw [width_filter, words_length]
    rfl
  exact (step.exists_mem_list.comp (Primrec.list_range.comp .snd) .id).primrecRel

private theorem away_mono {A B : Tree} (w : Word) (n : ℕ)
    (h : ∀ v ∈ Density.words n, A v → B v) :
    width (away A w) n ≤ width (away B w) n := by
  rw [← card_levelWords, ← card_levelWords]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨⟨ha, hp⟩, hl⟩ := mem_levelWords.mp hv
  exact mem_levelWords.mpr ⟨⟨h v ((Density.mem_words _ _).mpr hl) ha, hp⟩, hl⟩

private theorem live_anti {a : Code} {j s t : ℕ} {v : Word} (le : s ≤ t) :
    live a j t v → live a j s v := fun h he => h (evaln_mono le he)

private theorem live_limit {a : Code} {c : ℕ → RealCode} (ha : presents a c)
    (j : ℕ) (v : Word) : unpack (c j) v ↔ ∀ t, live a j t v := by
  constructor
  · intro hv t h
    have he := evaln_sound h
    rw [ha, Part.mem_some_iff] at he
    exact Bool.false_ne_true ((encode_injective he).trans hv)
  · intro h
    by_contra hv
    have he : encode false ∈ eval a (Nat.pair j (encode v)) := by
      rw [ha, Bool.eq_false_iff.mpr hv]
      exact Part.mem_some _
    obtain ⟨t, ht⟩ := evaln_complete.mp he
    exact h t ht

/-- Uniform lower bounds on row masses suffice to enumerate supported prefixes. -/
theorem support_test_lower {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j))) {b : ℕ → ℕ → ℕ × ℕ} (hb : Primrec₂ b) :
    ∃ R : ℕ → Word → ℕ → Prop, PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t) ∧
      (∀ j w {s t}, s ≤ t → R j w s → R j w t) ∧
      ∀ j, (∀ q : ℝ, q < μ.real {x | Path (unpack (c j)) x} ↔
        ∃ k, q < ((b j k).1 : ℝ) / ((b j k).2 + 1)) →
        ∀ w, supported (unpack (c j)) w ↔ ∃ t, R j w t := by
  obtain ⟨a, ha⟩ := presentation hc
  refine ⟨stage a b, stage_prim a hb, ?_, ?_⟩
  · rintro j w s t le ⟨n, hn, hl⟩
    exact ⟨n, mem_range.mpr ((mem_range.mp hn).trans_le le),
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (away_mono w n.unpair.2 fun _ _ => live_anti le)) hl⟩
  intro j hm w
  rw [supported_iff_level (ht j) w (b := b j) hm]
  constructor
  · rintro ⟨k, n, hn⟩
    obtain ⟨r, hr⟩ := uniform_stage (Density.words n)
      (fun v t => live a j t v → unpack (c j) v)
      (fun _ _ _ le h hv => h (live_anti le hv)) (by
        intro v _
        by_cases hv : unpack (c j) v
        · exact ⟨0, fun _ => hv⟩
        · rw [live_limit ha] at hv
          obtain ⟨t, ht⟩ := not_forall.mp hv
          exact ⟨t, fun h => (ht h).elim⟩)
    refine ⟨max r (Nat.pair k n + 1), Nat.pair k n, mem_range.mpr (by omega), ?_⟩
    rw [Nat.unpair_pair]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (away_mono w n
      fun v hv h => hr v hv (live_anti (le_max_left _ _) h))) hn
  · rintro ⟨t, n, _, hl⟩
    exact ⟨n.unpair.1, n.unpair.2, lt_of_le_of_lt (Nat.mul_le_mul_left _ (away_mono w n.unpair.2
      fun v _ h => (live_limit ha j v).mp h t)) hl⟩

/-- Positive support is uniformly semidecidable on rows of known endpoint mass. -/
theorem support_test {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j))) :
    ∃ R : ℕ → Word → ℕ → Prop, PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t) ∧
      (∀ j w {s t}, s ≤ t → R j w s → R j w t) ∧
      ∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) →
        ∀ w, supported (unpack (c j)) w ↔ ∃ t, R j w t := by
  obtain ⟨R, hr, hmono, hs⟩ := support_test_lower hc ht
    (b := fun _ _ => (d - 1, d - 1)) (Primrec.const (α := ℕ × ℕ) (d - 1, d - 1)).to₂
  refine ⟨R, hr, hmono, fun j hj => hs j ?_⟩
  intro q
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  simp only [hj, exists_const]
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel, sub_div, div_self hd₀.ne']

end Positive_Trees.Sharp
