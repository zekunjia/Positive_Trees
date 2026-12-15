module

public import Positive_Trees.HalfChoice
public import Positive_Trees.FlowChoice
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

private theorem first_of_prepend {O : Tapes} {w : ℕ → Word}
    (hw : Total O (fun k => encode (w k))) (x : RealCode) :
    computes O (fun k => Translations.prepend (w k) x 0) := by
  have hp := (Primrec.dom_bool Bool.toNat).comp
    ((Primrec.list_getD (x 0)).comp Search.pr_word (.const 0))
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp hw)
  intro k
  simp only [tape, Search.word_encode]
  cases w k <;> rfl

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
  have no (Y : ℕ → RealCode) (hy : computes {tape G} (fun k => Y k 0))
      (h : ∀ k, Path (unpack (c k)) (Y k)) : False := by
    obtain ⟨x, hx, he⟩ := solve _ Y hy h
    obtain ⟨r, hr, hp⟩ := decode _ _ hx he
    exact avoid r hr hp
  constructor
  · rintro ⟨g, hg, h⟩
    exact no (row g) (ChoiceTree.first_bits hg) h
  · rintro ⟨w, hw, h⟩
    apply no (fun k => Translations.prepend (w k) (row G 0)) (first_of_prepend hw _)
    intro k
    rw [← Translations.row_translate]
    exact (h k).1 0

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

end Positive_Trees
