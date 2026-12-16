module

public import Positive_Trees.FiniteCandidates
public import Positive_Trees.Translations

@[expose] public section

namespace Positive_Trees

open Denumerable Nat.Partrec Nat.Partrec.Code DNCFamily
open Translations (prepend translate row_translate prepend_injective)

namespace TwoPrefixChoice

/-- For a bit `b` and positive length `m`, the word consisting of `m-1` zeros and `b`. -/
def word (m b : ℕ) : Word := List.replicate (m - 1) false ++ [decide (b = 1)]

private theorem zero_block (x : RealCode) (n : ℕ) (h : ∀ i < n, x i = false) :
    block x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, h n (by omega), ih (fun i hi => h i (by omega))]
    rfl

private theorem block_word {m b : ℕ} (hm : 0 < m) (hb : b < 2) (x : RealCode) :
    block (prepend (word m b) x) m = b := by
  cases m with
  | zero => omega
  | succ n =>
    have hz : ∀ i < n, prepend (word (n+1) b) x i = false := by
      intro i hi
      simp [prepend, word, hi, show i < n + 1 by omega]
    have hl : prepend (word (n+1) b) x n = decide (b = 1) := by
      simp [prepend, word]
    rw [block, hl, zero_block _ n hz]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> rfl

/-- The bit fails precisely when it equals the defined diagonal value. -/
theorem solution_iff {m b : ℕ} (hm : 0 < m) (hb : b < 2) {G : RealCode}
    (hG : Function.Injective (row G)) (e : ℕ) :
    ArraySolution (unpack (codes m e)) (translate (word m b) G) ↔
      b ∉ eval (ofNat Code e) e := by
  constructor
  · intro h
    have hp := h.1 0
    rwa [row_translate, path_iff, block_word hm hb] at hp
  · intro h
    constructor
    · intro i
      rwa [row_translate, path_iff, block_word hm hb]
    · intro i j eq
      rw [row_translate, row_translate] at eq
      exact hG (prepend_injective _ eq)

/-- One choice of a bit per request, applied to every row of `G`. -/
def Selector (m : ℕ) (G : RealCode) (f : ℕ → ℕ) : Prop :=
  (∀ e, f e < 2) ∧ ∀ e, ArraySolution (unpack (codes m e)) (translate (word m (f e)) G)

theorem selector_iff {m : ℕ} (hm : 0 < m) {G : RealCode} (hG : Function.Injective (row G))
    (f : ℕ → ℕ) : Selector m G f ↔ FiniteDNC 2 f := by
  constructor
  · exact fun h => ⟨h.1, fun e => (solution_iff hm (h.1 e) hG e).mp (h.2 e)⟩
  · exact fun h => ⟨h.1, fun e => (solution_iff hm (h.1 e) hG e).mpr (h.2 e)⟩

/-- The same function works for all positive lengths and all arrays of distinct rows. -/
def UniformSelector (f : ℕ → ℕ) : Prop :=
  ∀ m > 0, ∀ G : RealCode, Function.Injective (row G) → Selector m G f

theorem uniform_iff (f : ℕ → ℕ) : UniformSelector f ↔ FiniteDNC 2 f := by
  constructor
  · intro h
    let G : RealCode := fun z => decide (z.unpair.1 = z.unpair.2)
    have hG : Function.Injective (row G) := by
      intro i j eq
      simpa [G, row] using congrFun eq j
    exact (selector_iff zero_lt_one hG f).mp (h 1 zero_lt_one G hG)
  · exact fun h _ hm _ hG => (selector_iff hm hG f).mpr h

end TwoPrefixChoice

open TwoPrefixChoice

/-- For each request one bit works for all positive lengths and all arrays of distinct rows. -/
theorem two_prefix_choice (e : ℕ) :
    ∃ b < 2, ∀ m > 0, ∀ G : RealCode, Function.Injective (row G) →
      ArraySolution (unpack (codes m e)) (translate (word m b) G) := by
  have bit : ∃ b < 2, b ∉ eval (ofNat Code e) e := by
    by_cases h : 0 ∈ eval (ofNat Code e) e
    · exact ⟨1, by decide, fun h' => Nat.zero_ne_one (Part.mem_unique h h')⟩
    · exact ⟨0, by decide, h⟩
  obtain ⟨b, hb, hd⟩ := bit
  exact ⟨b, hb, fun _ hm _ hG => (solution_iff hm hb hG e).mpr hd⟩

/-- PA degree is exactly the ability to compute one selector for all lengths and arrays. -/
theorem pa_iff_two_prefix_selector (O : Tapes) :
    PADegree O ↔ ∃ f, Total O f ∧ UniformSelector f := by
  simp only [uniform_iff, pa_iff_binary_dnc]

/-- Even at a single positive length, a non-PA oracle cannot compute a selector. -/
theorem no_two_prefix_selector_of_not_pa {O : Tapes} (hn : ¬ PADegree O)
    {m : ℕ} (hm : 0 < m) {G : RealCode} (hG : Function.Injective (row G)) :
    ¬ ∃ f, Total O f ∧ Selector m G f := by
  rintro ⟨f, ht, hs⟩
  exact hn ((pa_iff_binary_dnc O).mpr ⟨f, ht, (selector_iff hm hG f).mp hs⟩)

/-- Every unrestricted path table computes a selector for all lengths and arrays. -/
theorem table_two_prefix_selector (m : ℕ) (y : RealCode)
    (h : ∀ e, Path (unpack (codes m e)) (row y e)) :
    ∃ (p : Packet.Program ∅) (f : ℕ → ℕ), UniformSelector f ∧
      ∀ e, f e ∈ Packet.Program.run y p e := by
  obtain ⟨p, f, hd, hp⟩ := table_binary_dnc m y h
  exact ⟨p, f, (uniform_iff f).mpr hd, hp⟩

/-- For source blocks of length at least two, one table defeats every program on the
list, even for a single target length and a single array of distinct rows. -/
theorem no_finite_two_prefix_candidates {m : ℕ} (hm : 2 ≤ m) (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ e, Path (unpack (codes m e)) (row y e)) ∧
      ∀ p ∈ ps, ∀ n > 0, ∀ G : RealCode, Function.Injective (row G) →
        ¬ ∃ f, Selector n G f ∧ ∀ e, f e ∈ Packet.Program.run y p e := by
  obtain ⟨y, hy, hn⟩ := no_finite_dnc_candidates hm ps
  refine ⟨y, hy, ?_⟩
  rintro p hp n hpos G hG ⟨f, hs, hf⟩
  exact hn p hp ⟨f, (selector_iff hpos hG f).mp hs, hf⟩

end Positive_Trees
