module

public import Positive_Trees.SharpExample

@[expose] public section

namespace Positive_Trees

open DNCFamily Packet.Program

/-- Reading the first block of each even row suffices, independently of the odd rows. -/
theorem even_extractor (r : ℕ) {c : ℕ → RealCode} (h : ∀ j, c (2*j) = DNCFamily.codes r j) :
    ∃ p : Packet.Program ∅, ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC (2^r) y p := by
  obtain ⟨p, hp⟩ := SharpExample.read_block r
  have hd : Primrec (fun j : ℕ => 2*j) := Primrec.nat_mul.comp (.const 2) .id
  obtain ⟨q, hq⟩ := compile_old (Total.prim (O := ∅) hd)
  refine ⟨.comp p q, fun y hy => ?_⟩
  refine ⟨fun j => block (row y (2*j)) r, ⟨fun _ => block_lt _ _, ?_⟩, ?_⟩
  · intro j
    exact (path_iff r j _).mp (by rw [← h]; exact hy (2*j))
  · intro j
    simp [run, hp, hq]

end Positive_Trees
