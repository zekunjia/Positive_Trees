module

public import Positive_Trees.DNCPrograms
public import Positive_Trees.SharpExampleRows
public import Positive_Trees.StemProgram

@[expose] public section

namespace Positive_Trees

namespace SharpExample

open Packet Packet.Program DNCFamily

theorem read_block (r : ℕ) :
    ∃ p : Program ∅, ∀ y, run y p = fun e => Part.some (block (row y e) r) := by
  induction r with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨p, hp⟩ := ih
    have hj : Primrec (fun e : ℕ => Nat.pair e r) := Primrec₂.natPair.comp .id (.const r)
    have ha : Primrec (fun n : ℕ => 2 * n.unpair.1 + n.unpair.2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .unpair))
        (Primrec.snd.comp .unpair)
    obtain ⟨j, hj⟩ := compile_old (Total.prim (O := ∅) hj)
    obtain ⟨a, ha⟩ := compile_old (Total.prim (O := ∅) ha)
    refine ⟨.comp a (.pair p (.comp .fresh j)), ?_⟩
    intro y
    funext e
    simp only [run, ha, hp, hj, tape, ← Part.pure_eq_some, pure_bind, map_pure, pure_seq,
      Nat.unpair_pair, block, Nat.bit_val, row]

theorem read_label (r b : ℕ) :
    ∃ p : Program ∅, ∀ y e, block (row y e) r / b ∈ run y p e := by
  obtain ⟨p, hp⟩ := read_block r
  have hd : Primrec (fun n : ℕ => n / b) := Primrec.nat_div.comp .id (.const b)
  obtain ⟨q, hq⟩ := compile_old (Total.prim (O := ∅) hd)
  refine ⟨.comp q p, ?_⟩
  intro y e
  simp [run, hp, hq]

/-- Consecutive blocks of size `b` fit in `d` labels with the requested loss. -/
private theorem parameters {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : q < 1 - 1 / (d : ℝ) ∨ (q = 1 - 1 / (d : ℝ) ∧ ∃ r : ℕ, d = 2^r)) :
    ∃ r b : ℕ, 0 < b ∧ 2^r ≤ d * b ∧ q ≤ 1 - b / (2 : ℝ)^r := by
  rcases hq with hq | ⟨rfl, r, rfl⟩
  · obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hq)
      (show (1 : ℝ) / 2 < 1 by norm_num)
    rw [div_pow, one_pow] at hr
    have hd' : 0 < d := by omega
    let k := 2^r / d
    refine ⟨r, k + 1, Nat.succ_pos _, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact ((Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self k)).le
    have hk : (k : ℝ) ≤ (2 : ℝ)^r / d := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hd')]
      exact_mod_cast Nat.div_mul_le_self (2^r) d
    have hl : ((k + 1 : ℕ) : ℝ) / 2^r ≤ 1 / (d : ℝ) + 1 / 2^r := by
      have h2 := pow_pos (by norm_num : (0 : ℝ) < 2) r
      rw [Nat.cast_add, Nat.cast_one, add_div]
      apply add_le_add_left
      calc
        _ ≤ ((2 : ℝ)^r / d) / 2^r := div_le_div_of_nonneg_right hk h2.le
        _ = _ := by rw [div_right_comm, div_self h2.ne']
    linarith
  · exact ⟨r, 1, by decide, by simp, by simp⟩

theorem positive_parameters {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : q < 1 - 1 / (d : ℝ) ∨ (q = 1 - 1 / (d : ℝ) ∧ ∃ r : ℕ, d = 2^r)) :
    ∃ r b : ℕ, 0 < b ∧ 2^r ≤ d * b ∧ 0 < 1 - b / (2 : ℝ)^r ∧ q ≤ 1 - b / (2 : ℝ)^r := by
  have hquarter : (1 : ℝ) / 4 < 1 - 1 / (d : ℝ) := by
    have he := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hd :
      (2 : ℝ) ≤ d)
    linarith
  have hm : max q (1/4) < 1 - 1 / (d : ℝ) ∨
      (max q (1/4) = 1 - 1 / (d : ℝ) ∧ ∃ r : ℕ, d = 2^r) := by
    rcases hq with h | ⟨rfl, h⟩
    · exact Or.inl (max_lt h hquarter)
    · exact Or.inr ⟨max_eq_left hquarter.le, h⟩
  obtain ⟨r, b, hb, cover, hq'⟩ := parameters hd hm
  exact ⟨r, b, hb, cover, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
    ((le_max_right _ _).trans hq'), (le_max_left _ _).trans hq'⟩

end SharpExample

open SharpExample DNCFamily in
/-- A single extractor works below the threshold, and at the threshold
when the range size is a power of two. -/
theorem dnc_extractor_family {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : q < 1 - 1 / (d : ℝ) ∨ (q = 1 - 1 / (d : ℝ) ∧ ∃ r : ℕ, d = 2^r)) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i, 0 < Fair.μ.real {x | Path (unpack (c i)) x}) ∧
      (∀ i, q ≤ Fair.μ.real {x | Path (unpack (c i)) x}) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ i, Path (unpack (c i)) (row y i)) → ComputesDNC d y p := by
  obtain ⟨r, b, hb, cover, hpos, hq'⟩ := positive_parameters hd hq
  obtain ⟨c, hc, ht, hm, avoid⟩ := SharpExample.family r hb
  obtain ⟨p, hp⟩ := read_label r b
  refine ⟨c, hc, ht, fun i => hpos.trans_le (hm i), fun i => hq'.trans (hm i), p, ?_⟩
  intro y hy
  refine ⟨fun i => block (row y i) r / b, ⟨?_, fun i => avoid i _ (hy i)⟩, hp y⟩
  exact fun i => (Nat.div_lt_iff_lt_mul hb).mpr ((block_lt _ r).trans_le cover)

end Positive_Trees
