module

public import Positive_Trees.Stem
public import Positive_Trees.BadFormula
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Positive_Trees.Stem

open Packet

/-- Resolve all oracle-program obstructions while extending the stem arbitrarily far.
Distinctness of the finite stems yields an injective array in the common completion. -/
theorem generic {S T : Tree} {d : ℕ} {O : Tapes} (ho : O.Finite) (p : Stem)
    (hp : ∀ G, p.complete G → ∀ i, Path T (row G i))
    (hd : ∀ q ≤ p, q.stem.Nodup)
    (hb : ∀ (e : Program O) q, q ≤ p → ¬frame.Forces (Program.obstruction S d e) q) :
    ∃ G, ArraySolution T G ∧ invariant S (d+1) (insert (tape G) O) := by
  obtain ⟨list, hs⟩ := Program.listing ho.countable
  have dense (n : ℕ) (q : Stem) : ∃ r ≤ q, ∀ t ≤ r, n ≤ t.stem.length := by
    obtain ⟨r, hr, hn⟩ := q.longer n
    exact ⟨r, hr, fun _ h => hn.trans (length_mono h)⟩
  obtain ⟨c, G, h0, hc, -, hl, hg, -, ht⟩ := frame.truth_with p
    (fun i => Program.obstruction S d (list i)) (fun n t => n ≤ t.stem.length) dense
  have hcp (n : ℕ) : c n ≤ p := h0 ▸ hc (Nat.zero_le n)
  refine ⟨G, ⟨hp G (h0 ▸ hg 0), ?_⟩, (Program.invariant_iff S d O G).mpr ?_⟩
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
    obtain ⟨i, rfl⟩ := hs e
    obtain ⟨n, hn⟩ := (ht i).mp ((Program.obstruction_spec S d (list i) G).mpr he)
    exact hb (list i) (c n) (hcp n) hn

end Positive_Trees.Stem
