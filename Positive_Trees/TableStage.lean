module

public import Positive_Trees.PAFamily
public import Positive_Trees.ProgramPrefix

@[expose] public section

namespace Positive_Trees.DNCFamily

open Packet.Program

private theorem snapshot_empty (p : Packet.Program ∅) (r : ℕ) : p.snapshot r = 0 := by
  induction p with
  | zero | succ | left | right | fresh => rfl
  | old g => exact False.elim g.property
  | pair f g hf hg | comp f g hf hg | prec f g hf hg =>
    rw [snapshot, hf, hg]
    rfl
  | rfind f hf => exact hf

/-- Use the number of available rows both as a search bound and as the
length of the binary oracle prefix. -/
def test (m : ℕ) (p : Packet.Program ∅) (e : ℕ) (v : List ℕ) : Option ℕ :=
  p.evalPrefix 0 (seg (table m (fun j => v.getD j 0)) v.length) v.length e

theorem test_prim (m : ℕ) (p : Packet.Program ∅) : Primrec₂ (test m p) := by
  have bit : Primrec₂ (fun v : List ℕ => table m (fun j => v.getD j 0)) :=
    ((digits_prim m).comp
      ((Primrec.list_getD 0).comp .fst (Primrec.fst.comp (Primrec.unpair.comp .snd)))
      (Primrec.snd.comp (Primrec.unpair.comp .snd))).to₂
  have word : Primrec (fun v : List ℕ => seg (table m (fun j => v.getD j 0)) v.length) := by
    apply (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) bit).of_eq
    intro v
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [seg]
  exact p.evalPrefix_prim (.const 0) (word.comp .snd) (Primrec.list_length.comp .snd) .fst

private theorem table_agree (m : ℕ) {f g : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, f j = g j) :
    seg (table m f) n = seg (table m g) n := by
  apply seg_ext
  intro j hj
  unfold table
  rw [h _ ((Nat.unpair_left_le j).trans_lt hj)]

theorem test_sound {m e i : ℕ} {p : Packet.Program ∅} {v : List ℕ} {f : ℕ → ℕ}
    (h : test m p e v = some i) (hv : ∀ j < v.length, f j = v.getD j 0) :
    i ∈ run (table m f) p e := by
  refine (run_prefix_iff Packet.RealTapes.empty p _ _ _).mpr ⟨v.length, ?_⟩
  rw [snapshot_empty, table_agree m (g := fun j => v.getD j 0) hv]
  exact h

theorem test_complete {m e i : ℕ} {p : Packet.Program ∅} {f : ℕ → ℕ}
    (h : i ∈ run (table m f) p e) :
    ∃ N, ∀ v : List ℕ, N ≤ v.length → (∀ j < N, f j = v.getD j 0) → test m p e v = some i := by
  obtain ⟨N, hN⟩ := (run_prefix_iff Packet.RealTapes.empty p _ _ _).mp h
  refine ⟨N, fun v hv hagree => ?_⟩
  rw [table_agree m (g := fun j => v.getD j 0) hagree] at hN
  have hit := evalPrefix_mono Packet.RealTapes.empty hv (seg_mono _ hv) hN
  rw [snapshot_empty] at hit
  exact hit

end Positive_Trees.DNCFamily
