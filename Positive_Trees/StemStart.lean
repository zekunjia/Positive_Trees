module

public import Positive_Trees.StemProgram
public import Positive_Trees.RandomStep

@[expose] public section

namespace Positive_Trees

open Fair MeasureTheory

variable {O : Tapes}

private theorem entries_finite (w : List RealCode) : Set.Finite {x | x ∈ w} := by simp

theorem withStem_finite (ho : O.Finite) (w : List RealCode) : (withStem O w).Finite :=
  ho.union ((entries_finite w).image tape)

theorem withStem_real (hr : Packet.RealTapes O) (w : List RealCode) :
    Packet.RealTapes (withStem O w) := by
  rintro f (hf | ⟨x, _, rfl⟩)
  · exact hr f hf
  · exact ⟨x, rfl⟩

theorem withStem_append_singleton (O : Tapes) (w : List RealCode) (x : RealCode) :
    withStem O (w ++ [x]) = insert (tape x) (withStem O w) := by
  ext f
  simp [withStem, or_and_right, exists_or, eq_comm, or_comm, or_left_comm]

namespace Stem

theorem initial {O : Tapes} {S T : Tree} {d : ℕ} (ho : O.Finite) (hr : Packet.RealTapes O)
    (hi : Packet.invariant S d O) (ht : Closed T) (hp : Positive T) :
    ∃ p : Stem, (∀ G, p.complete G → ∀ i, Path T (row G i)) ∧
      ∀ q ≤ p, q.stem.Nodup ∧ (withStem O q.stem).Finite ∧
        Packet.RealTapes (withStem O q.stem) ∧ Packet.invariant S d (withStem O q.stem) := by
  let side (w : List RealCode) := w.Nodup ∧ Packet.invariant S d (withStem O w)
  have start : side [] := by simpa [side, withStem] using hi
  have next (w : List RealCode) (hw : side w) :
      ∀ᵐ x ∂μ, x ∈ {x | Path T x} → side (w ++ [x]) := by
    filter_upwards [RandomInvariant.step (withStem_finite ho w) (withStem_real hr w) hw.2,
      (entries_finite w).countable.ae_notMem μ] with x hx hn
    intro _
    refine ⟨List.nodup_append_comm.mpr ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨hn, hw.1⟩
    · rwa [withStem_append_singleton]
  let p : Stem := {
    stem := []
    pool := {x | Path T x}
    compact := Fair.compact_paths T
    positive := Fair.positive ht hp
    side := side
    start := start
    next := next }
  refine ⟨p, fun G hG i => hG.2 i (Nat.zero_le _), fun q hq => ?_⟩
  obtain ⟨_, w, he, _, hs⟩ := hq
  have hw : side w := by simpa only [List.append_nil] using hs [] q.start
  rw [he, show p.stem = [] by rfl, List.nil_append]
  exact ⟨hw.1, withStem_finite ho w, withStem_real hr w, hw.2⟩

end Stem

end Positive_Trees
