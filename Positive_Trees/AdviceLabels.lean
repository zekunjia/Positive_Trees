module

public import Positive_Trees.AdviceMachine
public import Positive_Trees.SharpExample

@[expose] public section

namespace Positive_Trees.CompactGame

open DNCFamily Packet Packet.Program Fair MeasureTheory

/-- At equality the k equal parts must have dyadic measure. -/
def Fits (k : ℕ) (ε : ℝ) : Prop :=
  1 / (k : ℝ) < ε ∨ (ε = 1 / (k : ℝ) ∧ ∃ r : ℕ, k = 2^r)

private theorem label (m b : ℕ) :
    ∃ q, ∀ x, block x m / b ∈ oracleEval q x := by
  obtain ⟨p, hp⟩ := SharpExample.read_label m b
  let f (x : RealCode) (i : ℕ) := x i.unpair.2
  obtain ⟨t, ht⟩ := p.substitute (U := ∅) (by exact Set.Subset.rfl) (.comp .fresh .right)
    f (by intro x; funext n; simp [run, tape, f])
  obtain ⟨e, he⟩ := oracle_index t
  refine ⟨(e,0), fun x => ?_⟩
  rw [he, ht]
  have hr : row (f x) 0 = x := by funext n; simp [row, f]
  simpa only [hr] using hp (f x) 0

private def cell (m b i : ℕ) : Set RealCode :=
  ⋃ j : Fin b, cylinder (seg (digits m (j.val + b*i)) m)

private theorem avoids {m b i : ℕ} (hb : 0 < b) {x : RealCode} (h : x ∉ cell m b i) :
    block x m / b ≠ i := by
  rintro rfl
  apply h
  refine Set.mem_iUnion.mpr ⟨⟨block x m % b, Nat.mod_lt _ hb⟩, ?_⟩
  simp only [Nat.mod_add_div]
  have hw : seg x m = seg (digits m (block x m)) m :=
    seg_eq_iff.mpr (block_eq.mp (block_digits (block_lt x m)).symm)
  rw [← hw]
  exact mem_seg.mpr rfl

private theorem small_cell (m b i : ℕ) :
    μ.real (cell m b i) ≤ b / (2 : ℝ)^m := by
  unfold cell
  apply (measureReal_iUnion_fintype_le _).trans
  simp [cylinder_mass, seg_length, div_eq_mul_inv]

/-- One public query, with different compact advice for each forbidden label. -/
theorem partition_query {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hf : Fits k ε) :
    ∃ q, ∃ K : Fin k → Set RealCode, (∀ i, Admissible ε oracleEval q (K i)) ∧
      ∀ i y, Reply oracleEval q (K i) y → y < k ∧ y ≠ i.val := by
  have h : 1 - ε < 1 - 1 / (k : ℝ) ∨
      (1 - ε = 1 - 1 / (k : ℝ) ∧ ∃ r : ℕ, k = 2^r) := by
    rcases hf with h | ⟨rfl,h⟩
    · exact Or.inl (sub_lt_sub_left h _)
    · exact Or.inr ⟨rfl,h⟩
  obtain ⟨m, b, hb, cover, _, loss⟩ := SharpExample.positive_parameters hk h
  obtain ⟨q, hq⟩ := label m b
  refine ⟨q, fun i => (cell m b i.val)ᶜ, fun i => ?_, ?_⟩
  · have ho : IsOpen (cell m b i.val) := isOpen_iUnion fun _ => (cylinder_clopen _).isOpen
    refine ⟨ho.isClosed_compl.isCompact, ?_, fun x _ => Part.dom_iff_mem.mpr ⟨_,hq x⟩⟩
    rw [probReal_compl_eq_one_sub ho.measurableSet]
    exact loss.trans (sub_le_sub_left (small_cell m b i.val) _)
  · rintro i y ⟨x,hx,hy⟩
    rw [Part.mem_unique hy (hq x)]
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr ((block_lt x m).trans_le cover), avoids hb hx⟩

end Positive_Trees.CompactGame
