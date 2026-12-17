module

public import Positive_Trees.ScheduleSafe
public import Positive_Trees.ScheduleDenial

@[expose] public section

namespace Positive_Trees

open MeasureTheory Fair Comb

namespace Schedule

open Packet

theorem preserve {b : ℕ} {O : ℕ → Tapes} {S : ℕ → Tree} {d : ℕ → ℕ}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, RealTapes (O i)) (p : Plan b)
    (hs : ∀ q ≤ p.base, ∀ i, invariant (S i) (d i) (withStem (O i) q.stem)) :
    ∃ G, p.base.complete G ∧ Linked b G ∧
      ∀ i, invariant (S i) (d i + 1) (insert (tape G) (O i)) := by
  apply generic_many ho p
  intro i e q hq hf
  obtain ⟨r,hle,hl,high⟩ := longer q 3
  have he : (frame b).Ensures q (fun G => e.bad (S i) (d i) G) :=
    ⟨_,hf,fun G => (Program.obstruction_spec (S i) (d i) e G).mp⟩
  have hc := (he.mono hle).imp (fun _ h => ((Program.bad_iff (S i) (d i) e _).mp h).2)
  obtain ⟨a,ha,E,hE,hV⟩ := transfer_step e r high hl (withStem_real (hr i) _)
    (hs _ (hle.trans hq) i) (hc.imp fun _ h => h.1)
  have hp := vol_pos b r.base.stem.length
  have low : rate r.base.stem.length ≤ 1/32 := (rate_anti hl).trans (by norm_num [rate])
  apply cannot_pass (by linarith only [hp,ha] : 0 < a) _ hE hV (hc.imp fun _ h => h.2)
  unfold Ample
  linarith only [ha,hp,mul_le_mul_of_nonneg_right low hp.le]

end Schedule

namespace Packet

open Schedule

/-- A single scheduled array of paths through a positive tree simultaneously
preserves every listed invariant at the next depth. -/
theorem scheduled_many {S : ℕ → Tree} {d : ℕ → ℕ} {O : ℕ → Tapes} {T : Tree}
    (ho : ∀ i, (O i).Finite) (hr : ∀ i, RealTapes (O i))
    (hi : ∀ i, invariant (S i) (d i) (O i)) (ht : Closed T) (hp : Positive T) :
    ∃ b G y, 1 ≤ b ∧ Scheduled T G y (schedule b) ∧
      ∀ i, invariant (S i) (d i + 1) (insert (tape G) (O i)) := by
  obtain ⟨p,he,_,paths,side⟩ := Stem.initial_many_pool ho hr hi ht hp
  obtain ⟨σ,hb,hm⟩ := Fair.density_above p.compact.isClosed.measurableSet p.positive
    (show (0:ℝ) < 1/2 by norm_num) 1
  have hv : 0 < μ.real (cylinder σ) := by rw [cylinder_mass]; positivity
  have hx := p.compact.inter_right (cylinder_clopen σ).isClosed
  have hy : 0 < μ.real (p.pool ∩ cylinder σ) := by linarith
  let q := p.restrict _ Set.inter_subset_left hx hy
  have le : q ≤ p := p.restrict_le _ _ _ _
  have len : q.stem = [] := he
  have e : schedule σ.length q.stem.length = σ.length := by simp [len,schedule]
  let r : Plan σ.length := {
    base := q
    hb := hb
    loc := by
      intro x ha y hy
      rw [e]
      exact (show seg x σ.length = σ from ha.2).trans (show seg y σ.length = σ from hy.2).symm
    thick := by
      change rate q.stem.length * vol σ.length q.stem.length < μ.real (p.pool ∩ cylinder σ)
      unfold vol
      rw [e,← cylinder_mass,len]
      norm_num [rate]
      linarith
    turn := by simp [len] }
  obtain ⟨G,hG,hl,hI⟩ := preserve ho hr r (fun s hs => (side s (hs.trans le)).2)
  obtain ⟨y,h⟩ := scheduled hl (paths G (Stem.complete_nested le hG))
  exact ⟨σ.length,G,y,hb,h,hI⟩

end Packet

end Positive_Trees
