module

public import Positive_Trees.PAFamily
public import Positive_Trees.FrameBridge
public import Positive_Trees.FiniteDNC

@[expose] public section

namespace Positive_Trees

/-- On the sole oracle `y`, program `p` computes a total binary DNC function. -/
def ComputesBinaryDNC (y : RealCode) (p : Packet.Program ∅) : Prop :=
  ∃ f : ℕ → ℕ, FiniteDNC 2 f ∧ ∀ e, f e ∈ Packet.Program.run y p e

open DNCFamily

/-- For one-bit blocks a single program works for every table of paths:
on input `e` it reads the first bit of row `e`. -/
theorem binary_candidate :
    ∃ p : Packet.Program ∅, ∀ y : RealCode,
      (∀ e, Path (unpack (codes 1 e)) (row y e)) → ComputesBinaryDNC y p := by
  refine ⟨.comp .fresh (.pair (.pair .left .right) .zero), ?_⟩
  intro y h
  refine ⟨fun e => block (row y e) 1, ⟨fun e => ?_, fun e => (path_iff _ _ _).mp (h e)⟩, ?_⟩
  · simpa using block_lt (row y e) 1
  intro e
  simp only [Packet.Program.run, ← Part.pure_eq_some, show (0 : Part ℕ) = pure 0 from rfl,
    map_pure, pure_seq, pure_bind]
  simp [block, Nat.bit_val, row, tape]

/-- For any block length, every table of paths computes a binary DNC
function. The witnessing program may depend on the table. -/
theorem table_binary_dnc (m : ℕ) (y : RealCode)
    (h : ∀ e, Path (unpack (codes m e)) (row y e)) :
    ∃ p : Packet.Program ∅, ComputesBinaryDNC y p := by
  let O : Tapes := insert (tape y) ∅
  have hy : computes O y := .oracle _ (Set.mem_insert _ _)
  obtain ⟨f, ht, hf⟩ := (table_iff m O).mp ⟨y, hy, h⟩
  have pa : PADegree O := (pa_iff_finite_dnc O (le_max_left 2 (2^m))).mpr
    ⟨f, ht, fun e => (hf.1 e).trans_le (le_max_right _ _), hf.2⟩
  obtain ⟨g, hg, hd⟩ := (pa_iff_binary_dnc O).mp pa
  obtain ⟨p, hp⟩ := Packet.Program.complete (O := ∅) (G := y) hg
  exact ⟨p, g, hd, fun e => by rw [hp]; exact Part.mem_some _⟩

end Positive_Trees
