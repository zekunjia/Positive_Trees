module

public import Positive_Trees.SchedulePreservation
public import Positive_Trees.Requests

@[expose] public section

namespace Positive_Trees.Translations

open MeasureTheory Filter Topology

variable {S : ℕ → Tree} {d : ℕ → ℕ} {O : ℕ → Tapes} {W : Tree}

/-- Without a prescribed initial fragment, the extra requests can be met
from the very first row while keeping one schedule for all requirements. -/
theorem scheduled_preserving {C : ℕ → Tree}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i))
    (hw : Closed W) (hp : Positive W) (hc : ∀ k, Closed (C k)) (hpos : ∀ k, Positive (C k)) :
    ∃ b g y, 1 ≤ b ∧ Scheduled W g y (Comb.schedule b) ∧
      (∀ i, Packet.invariant (S i) (d i + 1) (insert (tape g) (O i))) ∧
      ∀ k, ∃ w, ArraySolution (C k) (translate w g) := by
  let P (g : RealCode) := ∃ b y, 1 ≤ b ∧ Scheduled (fun _ => True) g y (Comb.schedule b) ∧
    ∀ i, Packet.invariant (S i) (d i + 1) (insert (tape g) (O i))
  have step (T : Tree) (ht : Closed T) (pos : Positive T) :
      ∃ g, ArraySolution T g ∧ P g := by
    obtain ⟨b, g, y, hb, hs, hinv⟩ := Packet.scheduled_many ho hr hi ht pos
    exact ⟨g, hs.solution, b, y, hb,
      ⟨hs.increasing, fun _ _ => trivial, hs.agrees, hs.leaves⟩, hinv⟩
  obtain ⟨g, hg, ⟨b, y, hb, hs, hinv⟩, more⟩ := with_preservation P step hw hp hc hpos
  exact ⟨b, g, y, hb, ⟨hs.increasing, hg.1, hs.agrees, hs.leaves⟩, hinv, more⟩

private theorem positive_representation {C : Set RealCode} (hc : IsClosed C)
    (hp : 0 < Fair.μ.real C) :
    ∃ T, Closed T ∧ Positive T ∧ ∀ x, Path T x ↔ x ∈ C := by
  let T : Tree := fun s => ∃ x ∈ C, x ∈ cylinder s
  have inc (x : RealCode) (hx : x ∈ C) : Path T x := fun _ => ⟨x, hx, mem_seg.mpr rfl⟩
  refine ⟨T, ?_, ?_, fun x => ⟨?_, inc x⟩⟩
  · rintro s t p ⟨x, hx, hm⟩
    exact ⟨x, hx, cyl_anti p hm⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp (show (1 : ℝ)/2 < 1 by norm_num)
    refine ⟨k, fun n => ?_⟩
    have sub : C ⊆ {x | T (seg x n)} := fun x hx => inc x hx n
    have est := hk.le.trans (measureReal_mono sub)
    rw [div_pow, one_pow, Fair.level_mass, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, mul_comm] at est
    exact_mod_cast est
  · intro hx
    choose y hy eq using (show ∀ n, ∃ y ∈ C, y ∈ cylinder (seg x n) from hx)
    have ht : Tendsto y atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (seg_eq_iff.mp (mem_seg.mp (eq n)) i hn).symm
    exact hc.mem_of_tendsto ht (Eventually.of_forall hy)

/-- Additional requests may be arbitrary closed sets of positive fair
measure. No computability of their presentations is required. -/
theorem scheduled_closed_requests {C : ℕ → Set RealCode}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, Packet.RealTapes (O i))
    (hi : ∀ i, Packet.invariant (S i) (d i) (O i))
    (hw : Closed W) (hp : Positive W) (hc : ∀ k, IsClosed (C k))
    (hpos : ∀ k, 0 < Fair.μ.real (C k)) :
    ∃ b g y, 1 ≤ b ∧ Scheduled W g y (Comb.schedule b) ∧
      (∀ i, Packet.invariant (S i) (d i + 1) (insert (tape g) (O i))) ∧
      ∀ k, ∃ w, ∀ j, prepend w (row g j) ∈ C k := by
  choose T ht hp' he using fun k => positive_representation (hc k) (hpos k)
  obtain ⟨b, g, y, hb, hs, hinv, h⟩ := scheduled_preserving ho hr hi hw hp ht hp'
  refine ⟨b, g, y, hb, hs, hinv, fun k => ?_⟩
  obtain ⟨w, hw⟩ := h k
  exact ⟨w, fun j => (he k _).mp (by rw [← row_translate]; exact hw.1 j)⟩

end Positive_Trees.Translations
