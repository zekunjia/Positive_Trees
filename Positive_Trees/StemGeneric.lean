module

public import Positive_Trees.Stem
public import Positive_Trees.BadFormula
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Positive_Trees.Stem

open Packet

/-- A common completion avoids all programs for each of countably many oracle sets. -/
theorem generic_many {S : ℕ → Tree} {T : Tree} {d : ℕ → ℕ} {O : ℕ → Tapes}
    (ho : ∀ i, (O i).Finite) (p : Stem)
    (hp : ∀ G, p.complete G → ∀ i, Path T (row G i))
    (hd : ∀ q ≤ p, q.stem.Nodup)
    (hb : ∀ i (e : Program (O i)) q, q ≤ p →
      ¬frame.Forces (Program.obstruction (S i) (d i) e) q) :
    ∃ G, ArraySolution T G ∧ ∀ i, invariant (S i) (d i + 1) (insert (tape G) (O i)) := by
  choose list hs using fun i => Program.listing (ho i).countable
  let φ (i j : ℕ) := Program.obstruction (S i) (d i) (list i j)
  have dense (n : ℕ) (q : Stem) : ∃ r ≤ q, ∀ t ≤ r, n ≤ t.stem.length := by
    obtain ⟨r, hr, hn⟩ := q.longer n
    exact ⟨r, hr, fun _ h => hn.trans (length_mono h)⟩
  obtain ⟨c, G, h0, hc, -, hl, hg, -, ht⟩ := frame.truth_with p
    (fun n => φ n.unpair.1 n.unpair.2) (fun n t => n ≤ t.stem.length) dense
  have hcp (n : ℕ) : c n ≤ p := h0 ▸ hc (Nat.zero_le n)
  refine ⟨G, ⟨hp G (h0 ▸ hg 0), ?_⟩, fun i => (Program.invariant_iff (S i) (d i) (O i) G).mpr ?_⟩
  · intro i j he
    let n := max i j + 1
    have hi : i < (c (n+1)).stem.length :=
      (Nat.lt_succ_of_le (le_max_left i j)).trans_le (hl n)
    have hj : j < (c (n+1)).stem.length :=
      (Nat.lt_succ_of_le (le_max_right i j)).trans_le (hl n)
    have hfit : (c (n+1)).complete G := hg (n+1)
    rw [hfit.1 i hi, hfit.1 j hj] at he
    exact (hd _ (hcp (n+1))).getElem_inj_iff.mp he
  · intro e he
    obtain ⟨j, rfl⟩ := hs i e
    have h : (φ i j).Holds G := (Program.obstruction_spec _ _ _ G).mpr he
    have truth := ht (Nat.pair i j)
    rw [Nat.unpair_pair] at truth
    obtain ⟨n, hn⟩ := truth.mp h
    exact hb i (list i j) (c n) (hcp n) hn

/-- Resolve all oracle-program obstructions while extending the stem arbitrarily far.
Distinctness of the finite stems yields an injective array in the common completion. -/
theorem generic {S T : Tree} {d : ℕ} {O : Tapes} (ho : O.Finite) (p : Stem)
    (hp : ∀ G, p.complete G → ∀ i, Path T (row G i))
    (hd : ∀ q ≤ p, q.stem.Nodup)
    (hb : ∀ (e : Program O) q, q ≤ p → ¬frame.Forces (Program.obstruction S d e) q) :
    ∃ G, ArraySolution T G ∧ invariant S (d+1) (insert (tape G) O) := by
  obtain ⟨G,hG,hi⟩ := generic_many (S := fun _ => S) (O := fun _ => O) (d := fun _ => d)
    (fun _ => ho) p hp hd (fun _ => hb)
  exact ⟨G,hG,hi 0⟩

end Positive_Trees.Stem
