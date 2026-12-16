module

public import Positive_Trees.HalfChoice
public import Positive_Trees.PADegree
public import Positive_Trees.Requests

@[expose] public section

namespace Positive_Trees

open Encodable

private theorem separate_translations {C : ℕ → Tree}
    (hc : ∀ k, Closed (C k)) (hp : ∀ k, Positive (C k)) :
    ∃ G, ArraySolution (unpack Small.code) G ∧
      (∀ k, ∃ w, computes {tape G} (Translations.translate w G) ∧
        ArraySolution (C k) (Translations.translate w G)) ∧
      (∀ r, computes {tape G} r → ¬ PerfectInside (unpack Small.code) (unpack r)) ∧
      ∀ h, computes {tape G} h → (∀ j, Path (unpack Small.code) (row h j)) →
        (derived (Packet.arrayClosure h)).Finite := by
  obtain ⟨G, hg, hi, hw⟩ := Translations.master_preserving
    (O := fun _ => ∅) (S := fun _ => unpack Small.code) (d := fun _ => 0)
    (fun _ => Set.finite_empty) (fun _ => Packet.RealTapes.empty)
    (fun _ => Packet.initial) Small.code_closed Small.code_positive hc hp
  have h1 : Packet.invariant (unpack Small.code) 1 {tape G} := by simpa using hi 0
  refine ⟨G, hg, fun k => ?_, Packet.excludes h1, fun h hh hpath => ?_⟩
  · obtain ⟨w, hw⟩ := hw k
    exact ⟨w, Translations.computes_translate (.oracle _ (Set.mem_singleton _)) w, hw⟩
  · exact Packet.array_rank h1 hh hpath

/-- A single sequence through the fixed computable tree can compute a separate
sequence through each requested tree while computing no perfect subtree of the
fixed tree. Its computable sequences there have only finitely many limit points. -/
theorem separate_choices {C : ℕ → Tree} (hc : ∀ k, Closed (C k)) (hp : ∀ k, Positive (C k)) :
    ∃ G, ArraySolution (unpack Small.code) G ∧
      (∀ k, ∃ g, computes {tape G} g ∧ ArraySolution (C k) g) ∧
      (∀ r, computes {tape G} r → ¬ PerfectInside (unpack Small.code) (unpack r)) ∧
      ∀ h, computes {tape G} h → (∀ j, Path (unpack Small.code) (row h j)) →
        (derived (Packet.arrayClosure h)).Finite := by
  obtain ⟨G, hg, hw, hn, hd⟩ := separate_translations hc hp
  refine ⟨G, hg, fun k => ?_, hn, hd⟩
  obtain ⟨w, he, hs⟩ := hw k
  exact ⟨_, he, hs⟩

/-- Given a computable tree with a positive finite cut bound, the first bits
of paths through a uniformly computable family of trees of measure at least
one half suffice to compute a perfect subtree with the same exponent and
half the given bound. -/
theorem first_bits_preserve_bound {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : Flow.Bound (unpack s) a b k) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i n, 2^n ≤ 2 * width (unpack (c i)) n) ∧
      ∀ (O : Tapes) (Y : ℕ → RealCode), computes O (fun i => Y i 0) →
        (∀ i, Path (unpack (c i)) (Y i)) →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) ∧
          Flow.Bound (unpack r) a b (k+1) := by
  obtain ⟨z, hz, ht, hi, decode⟩ := ChoiceTree.flow_instance_of_bound hs hc ha hab hk
  obtain ⟨c, ce, cc, cw, solve⟩ := ChoiceTree.encode_path hz ht hi
  refine ⟨c, ce, cc, cw, fun O Y hy hY => ?_⟩
  obtain ⟨x, hx, px⟩ := solve O Y hy hY
  exact decode O x hx px

/-- At exponent one, a single path table computes a perfect subtree retaining
at least half the supplied lower bound on the measure of the original tree. -/
theorem table_preserves_measure {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) {k : ℕ} (hk : ∀ n, 2^n ≤ 2^k * width (unpack s) n) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i n, 2^n ≤ 2 * width (unpack (c i)) n) ∧
      ∀ (O : Tapes) (y : RealCode), computes O y →
        (∀ i, Path (unpack (c i)) (row y i)) →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) ∧
           ∀ n, 2^n ≤ 2^(k+1) * width (unpack r) n := by
  obtain ⟨c, ce, cc, cw, solve⟩ := first_bits_preserve_bound hs hc le_rfl le_rfl
    ((bound_one_iff _ _).mpr hk)
  refine ⟨c, ce, cc, cw, fun O y hy hY => ?_⟩
  obtain ⟨r, hr, hp, hb⟩ := solve O (row y) (ChoiceTree.first_bits hy) hY
  exact ⟨r, hr, hp, (bound_one_iff _ _).mp hb⟩

/-- For every computable positive tree there are uniformly computable trees
of measure at least one half such that any oracle computing a single table of
paths through them computes a perfect subtree of the original tree. -/
theorem uniform_paths_compute_perfect {s : RealCode} (hs : computes ∅ s)
    (hc : Closed (unpack s)) (hp : Positive (unpack s)) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ k, Closed (unpack (c k))) ∧
      (∀ k n, 2^n ≤ 2 * width (unpack (c k)) n) ∧
      ∀ (O : Tapes) (g : RealCode), computes O g → (∀ k, Path (unpack (c k)) (row g k)) →
        ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨c, ce, cc, cw, solve⟩ := table_preserves_measure hs hc hk
  refine ⟨c, ce, cc, cw, fun O g hg hy => ?_⟩
  obtain ⟨r, hr, pr, _⟩ := solve O g hg hy
  exact ⟨r, hr, pr⟩

private theorem table_of_words {G : RealCode} {w : ℕ → Word}
    (hw : Total {tape G} (fun i => encode (w i))) :
    computes {tape G} (fun n => Translations.prepend (w n.unpair.1) (row G 0) n.unpair.2) := by
  let W (n : ℕ) := Search.word n.unpair.1
  have pw : Primrec W := Search.pr_word.comp (Primrec.fst.comp Primrec.unpair)
  have len := Primrec.list_length.comp pw
  have pos := Primrec.snd.comp Primrec.unpair
  have shift := Primrec.nat_sub.comp pos len
  have read : Total {tape G} (fun n => (G n).toNat) := .oracle _ (Set.mem_singleton _)
  have input := (hw.comp Total.left).pair Total.right
  have tail := read.comp ((Total.const 0).pair ((Total.prim shift).comp input))
  have pick := Primrec.ite ((Primrec.nat_lt.comp pos len).comp (Primrec.fst.comp Primrec.unpair))
    (((Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp pw pos)).comp
      (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)
  apply Nat.RecursiveIn.of_eq ((Total.prim pick).comp (input.pair tail))
  intro n
  by_cases h : n.unpair.2 < (w n.unpair.1).length <;>
    simp [tape, W, Translations.prepend, row, h, List.getD_eq_getElem?_getD]

private theorem no_uniform_words {G : RealCode} {C : ℕ → Tree}
    (hn : ¬ ∃ y, computes {tape G} y ∧ ∀ i, Path (C i) (row y i)) :
    ¬ ∃ w : ℕ → Word, Total {tape G} (fun i => encode (w i)) ∧
      ∀ i, ArraySolution (C i) (Translations.translate (w i) G) := by
  rintro ⟨w, hw, hs⟩
  let y : RealCode := fun n => Translations.prepend (w n.unpair.1) (row G 0) n.unpair.2
  refine hn ⟨y, table_of_words hw, fun i => ?_⟩
  have hy : row y i = row (Translations.translate (w i) G) 0 := by
    rw [Translations.row_translate]
    funext j
    simp only [y, row, Nat.unpair_pair]
  rw [hy]
  exact (hs i).1 0

/-- For the fixed tree, neither a uniform choice of one path per request nor
a uniform choice of prefix words is possible while avoiding perfect subtrees. -/
theorem nonuniform_choices :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ k, Closed (unpack (c k))) ∧
      (∀ k n, 2^n ≤ 2 * width (unpack (c k)) n) ∧
      ∀ G : RealCode, (∀ r, computes {tape G} r →
        ¬ PerfectInside (unpack Small.code) (unpack r)) →
        (¬ ∃ g, computes {tape G} g ∧ ∀ k, Path (unpack (c k)) (row g k)) ∧
        ¬ ∃ w : ℕ → Word, Total {tape G} (fun k => encode (w k)) ∧
          ∀ k, ArraySolution (unpack (c k)) (Translations.translate (w k) G) := by
  obtain ⟨z, hz, ht, hi, decode⟩ := ChoiceTree.flow_instance
  obtain ⟨c, ce, cc, cw, solve⟩ := ChoiceTree.encode_path hz ht hi
  refine ⟨c, ce, cc, cw, fun G avoid => ?_⟩
  have hn : ¬ ∃ y, computes {tape G} y ∧ ∀ i, Path (unpack (c i)) (row y i) := by
    rintro ⟨y, hy, h⟩
    obtain ⟨x, hx, he⟩ := solve _ (row y) (ChoiceTree.first_bits hy) h
    obtain ⟨r, hr, hp⟩ := decode _ _ hx he
    exact avoid r hr hp
  exact ⟨hn, no_uniform_words hn⟩

/-- For the same list and oracle, prefixing works separately for each tree,
but neither one path per tree nor suitable prefix words can be computed
uniformly. The oracle still avoids perfect subtrees of the fixed tree. -/
theorem separate_but_not_uniform :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ k, Closed (unpack (c k))) ∧
      (∀ k n, 2^n ≤ 2 * width (unpack (c k)) n) ∧
      ∃ G, ArraySolution (unpack Small.code) G ∧
        (∀ k, ∃ w, computes {tape G} (Translations.translate w G) ∧
          ArraySolution (unpack (c k)) (Translations.translate w G)) ∧
        (∀ r, computes {tape G} r → ¬ PerfectInside (unpack Small.code) (unpack r)) ∧
        (∀ h, computes {tape G} h → (∀ j, Path (unpack Small.code) (row h j)) →
          (derived (Packet.arrayClosure h)).Finite) ∧
        (¬ ∃ y, computes {tape G} y ∧ ∀ k, Path (unpack (c k)) (row y k)) ∧
        ¬ ∃ w : ℕ → Word, Total {tape G} (fun k => encode (w k)) ∧
          ∀ k, ArraySolution (unpack (c k)) (Translations.translate (w k) G) := by
  obtain ⟨c, hc, ht, hw, h⟩ := nonuniform_choices
  obtain ⟨G, hG, ha, hn, hd⟩ := separate_translations ht
    (fun k => ⟨1, fun n => by simpa only [pow_one] using hw k n⟩)
  exact ⟨c, hc, ht, hw, G, hG, ha, hn, hd, h G hn⟩

private theorem positive_of_half {T : Tree} (h : 1 / 2 ≤ Fair.μ.real {x | Path T x}) :
    Positive T := by
  refine ⟨1, fun n => ?_⟩
  have sub : {x | Path T x} ⊆ {x | T (seg x n)} := fun _ hx => hx n
  have hl := h.trans (MeasureTheory.measureReal_mono sub)
  rw [Fair.level_mass, div_le_div_iff₀ zero_lt_two (pow_pos zero_lt_two _),
    one_mul, mul_comm] at hl
  rw [pow_one]
  exact_mod_cast hl

/-- One non-PA sequence through the fixed tree gives separate solutions to
all computable positive trees by prefixing. For every real q below one,
some uniformly computable list of trees of measure at least q admits
neither a path table nor suitable prefix words computable from that sequence. -/
theorem universal_separate_choice :
    ∃ G, ArraySolution (unpack Small.code) G ∧
      (∀ s : RealCode, computes ∅ s → Closed (unpack s) → Positive (unpack s) →
        ∃ w, computes {tape G} (Translations.translate w G) ∧
          ArraySolution (unpack s) (Translations.translate w G)) ∧
      (∀ r, computes {tape G} r → ¬ PerfectInside (unpack Small.code) (unpack r)) ∧
      (∀ h, computes {tape G} h → (∀ j, Path (unpack Small.code) (row h j)) →
        (derived (Packet.arrayClosure h)).Finite) ∧
      ¬ PADegree {tape G} ∧
      ∀ q : ℝ, q < 1 → ∃ c : ℕ → RealCode, Computable₂ c ∧
        (∀ i, Closed (unpack (c i))) ∧
        (∀ i, q ≤ Fair.μ.real {x | Path (unpack (c i)) x}) ∧
        (∀ O : Tapes, (∃ y, computes O y ∧ ∀ i, Path (unpack (c i)) (row y i)) ↔ PADegree O) ∧
        (∀ i, ∃ w, computes {tape G} (Translations.translate w G) ∧
          ArraySolution (unpack (c i)) (Translations.translate w G)) ∧
        (¬ ∃ y, computes {tape G} y ∧ ∀ i, Path (unpack (c i)) (row y i)) ∧
        ¬ ∃ w : ℕ → Word, Total {tape G} (fun i => encode (w i)) ∧
          ∀ i, ArraySolution (unpack (c i)) (Translations.translate (w i) G) := by
  classical
  let T (i : ℕ) := unpack (Construction.listing ∅ i)
  let C (i : ℕ) := if Closed (T i) ∧ Positive (T i) then T i else unpack Small.code
  have good (i : ℕ) : Closed (C i) ∧ Positive (C i) := by
    unfold C
    split
    · assumption
    · exact ⟨Small.code_closed, Small.code_positive⟩
  obtain ⟨G, hg, hw, hn, hd⟩ :=
    separate_translations (fun i => (good i).1) (fun i => (good i).2)
  have all (s : RealCode) (hs : computes ∅ s) (hc : Closed (unpack s))
      (hp : Positive (unpack s)) :
      ∃ w, computes {tape G} (Translations.translate w G) ∧
        ArraySolution (unpack s) (Translations.translate w G) := by
    obtain ⟨i, hi⟩ := Construction.listing_complete (z := s) Set.finite_empty hs
    simpa only [C, T, hi, ite_eq_left (And.intro hc hp)] using hw i
  have np : ¬ PADegree {tape G} := by
    intro pa
    obtain ⟨z, hz, ht, hi, decode⟩ := ChoiceTree.flow_instance
    obtain ⟨x, hx, hpx⟩ := pa z hz ht hi
    obtain ⟨r, hr, hpr⟩ := decode _ x hx hpx
    exact hn r hr hpr
  refine ⟨G, hg, all, hn, hd, np, fun q hq => ?_⟩
  obtain ⟨c, hc, ht, hm, he⟩ := pa_family (max_lt hq (by norm_num : (1 : ℝ) / 2 < 1))
  have no := mt (he {tape G}).mp np
  refine ⟨c, hc, ht, fun i => (le_max_left _ _).trans (hm i), he, fun i => ?_,
    no, no_uniform_words no⟩
  exact all (c i) ((computes_empty_iff _).mpr (hc.comp (.const i) .id)) (ht i)
    (positive_of_half ((le_max_right _ _).trans (hm i)))

end Positive_Trees
