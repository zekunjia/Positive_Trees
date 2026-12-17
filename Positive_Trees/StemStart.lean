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

/-- A finite list of distinct paths can be extended while preserving countably many
invariants for the oracles augmented by the individual entries of the list. -/
theorem initial_many_pool {O : ℕ → Tapes} {S : ℕ → Tree} {d : ℕ → ℕ} {T : Tree}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i)) (ht : Closed T) (hp : Positive T) :
    ∃ p : Stem, p.stem = [] ∧ p.pool = {x | Path T x} ∧ (∀ G, p.complete G → ∀ i, Path T (row G i)) ∧
      ∀ q ≤ p, q.stem.Nodup ∧ ∀ i, Packet.invariant (S i) (d i) (withStem (O i) q.stem) := by
  let side (w : List RealCode) :=
    w.Nodup ∧ ∀ i, Packet.invariant (S i) (d i) (withStem (O i) w)
  have start : side [] := by simpa [side, withStem] using hi
  have next (w : List RealCode) (hw : side w) :
      ∀ᵐ x ∂μ, x ∈ {x | Path T x} → side (w ++ [x]) := by
    have step (i : ℕ) := RandomInvariant.step
      (withStem_finite (ho i) w) (withStem_real (hr i) w) (hw.2 i)
    filter_upwards [ae_all_iff.mpr step, (entries_finite w).countable.ae_notMem μ] with x hx hn
    intro _
    refine ⟨List.nodup_append_comm.mpr ?_, fun i => ?_⟩
    · exact List.nodup_cons.mpr ⟨hn, hw.1⟩
    · rw [withStem_append_singleton]
      exact hx i
  let p : Stem := {
    stem := []
    pool := {x | Path T x}
    compact := Fair.compact_paths T
    positive := Fair.positive ht hp
    side := side
    start := start
    next := next }
  refine ⟨p, rfl, rfl, fun G hG i => hG.2 i (Nat.zero_le _), fun q hq => ?_⟩
  obtain ⟨_, w, he, _, hs⟩ := hq
  have hw : side w := by simpa only [List.append_nil] using hs [] q.start
  rw [he, show p.stem = [] by rfl, List.nil_append]
  exact hw

/-- A finite list of distinct paths can be extended while preserving countably many
invariants for the oracles augmented by the individual entries of the list. -/
theorem initial_many {O : ℕ → Tapes} {S : ℕ → Tree} {d : ℕ → ℕ} {T : Tree}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i)) (ht : Closed T) (hp : Positive T) :
    ∃ p : Stem, (∀ G, p.complete G → ∀ i, Path T (row G i)) ∧
      ∀ q ≤ p, q.stem.Nodup ∧ ∀ i, Packet.invariant (S i) (d i) (withStem (O i) q.stem) := by
  obtain ⟨p,_,_,h,h'⟩ := initial_many_pool ho hr hi ht hp
  exact ⟨p,h,h'⟩

/-- The single-invariant case of `initial_many`, recording that adjoining the stem
leaves a finite set of binary oracles. -/
theorem initial {O : Tapes} {S T : Tree} {d : ℕ} (ho : O.Finite) (hr : Packet.RealTapes O)
    (hi : Packet.invariant S d O) (ht : Closed T) (hp : Positive T) :
    ∃ p : Stem, (∀ G, p.complete G → ∀ i, Path T (row G i)) ∧
      ∀ q ≤ p, q.stem.Nodup ∧ (withStem O q.stem).Finite ∧
        Packet.RealTapes (withStem O q.stem) ∧ Packet.invariant S d (withStem O q.stem) := by
  obtain ⟨p,hp',hs⟩ := initial_many (O := fun _ => O) (S := fun _ => S) (d := fun _ => d)
    (fun _ => ho) (fun _ => hr) (fun _ => hi) ht hp
  exact ⟨p,hp',fun q hq => ⟨(hs q hq).1, withStem_finite ho _, withStem_real hr _, (hs q hq).2 0⟩⟩

end Stem

end Positive_Trees
