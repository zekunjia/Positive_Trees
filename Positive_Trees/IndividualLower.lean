module

public import Positive_Trees.SharpExample

@[expose] public section

namespace Positive_Trees

namespace IndividualLower

open Denumerable Encodable Nat.Partrec.Code DNCFamily Packet.Program
open Nat.Partrec (Code)

/-- Ordinary labels answer immediately; the extra label waits for the diagonal. -/
private def answer (d e k : ℕ) : Part ℕ :=
  Part.map (fun z => if k < d then k else if z = 0 then 1 else 0)
    (eval (if k < d then Code.zero else ofNat Code e) e)

private theorem answer_partrec (d : ℕ) :
    Partrec (fun n : ℕ => answer d n.unpair.1 n.unpair.2) := by
  have hs : Primrec (fun n : ℕ => if n.unpair.2 < d then Code.zero else ofNat Code n.unpair.1) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp .unpair) (.const d)) (.const Code.zero)
      ((Primrec.ofNat Code).comp (Primrec.fst.comp .unpair))
  have hk : Primrec (fun p : ℕ × ℕ => p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp .fst)
  have hm : Computable₂ (fun n z : ℕ => if n.unpair.2 < d then n.unpair.2
      else if z = 0 then 1 else 0) :=
    (Primrec.ite (Primrec.nat_lt.comp hk (.const d)) hk
      (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const 1) (.const 0))).to_comp
  exact (eval_part.comp hs.to_comp (Computable.fst.comp .unpair)).map hm

private theorem immediate {k d : ℕ} (h : k < d) (e : ℕ) : k ∈ answer d e k := by
  simp [answer, h, show eval Code.zero e = Part.some 0 from rfl]

/-- Omit the diagonal value on convergence and the waiting label on divergence. -/
private theorem omit_one {d : ℕ} (hd : 2 ≤ d) (e : ℕ) :
    ∃ a : ℕ, ∀ k < d+1, k ≠ a →
      ∃ v < d, v ∉ eval (ofNat Code e) e ∧ v ∈ answer d e k := by
  by_cases h : (eval (ofNat Code e) e).Dom
  · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp h
    have he := Part.eq_some_iff.mpr hz
    refine ⟨z, ?_⟩
    intro k _ hk
    by_cases lt : k < d
    · exact ⟨k, lt, fun h' => hk (Part.mem_unique h' hz), immediate lt e⟩
    cases z with
    | zero => exact ⟨1, hd, by simp [he], by simp [answer, lt, he]⟩
    | succ z => exact ⟨0, by omega, by simp [he], by simp [answer, lt, he]⟩
  · refine ⟨d, ?_⟩
    intro k hk ne
    have lt : k < d := by omega
    exact ⟨k, lt, fun h' => h (Part.dom_iff_mem.mpr ⟨_, h'⟩), immediate lt e⟩

private def index (a : ℕ) := encode (Code.const a)

private theorem index_spec (a : ℕ) : a ∈ eval (ofNat Code (index a)) (index a) := by
  simp [index, ofNat_encode, eval_const]

private theorem reader (d r b : ℕ) :
    ∃ p : Packet.Program ∅, ∀ y e, run y p e = answer d e (block (row y e) r / b) := by
  obtain ⟨l, hl⟩ := SharpExample.read_label r b
  have h : Nat.RecursiveIn (∅ : Tapes) (fun n => answer d n.unpair.1 n.unpair.2) :=
    (Partrec.nat_iff.mp (answer_partrec d)).recursiveIn
  obtain ⟨a, ha⟩ := compile_old h
  refine ⟨.comp a (.pair (.pair .left .right) l), ?_⟩
  intro y e
  simp only [run, ha, Part.eq_some_iff.mpr (hl y e), ← Part.pure_eq_some,
    map_pure, pure_seq, pure_bind, Nat.pair_unpair, Nat.unpair_pair]

end IndividualLower

open IndividualLower DNCFamily in
/-- With individually computable trees a single extractor can use one
extra label, attaining the endpoint when `d+1` is a power of two. -/
theorem individual_extractor_family {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : q < 1 - 1 / ((d : ℝ) + 1) ∨
      (q = 1 - 1 / ((d : ℝ) + 1) ∧ ∃ r : ℕ, d+1 = 2^r)) :
    ∃ c : ℕ → RealCode, (∀ j, Computable (c j)) ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 0 < Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, q ≤ Fair.μ.real {x | Path (unpack (c j)) x}) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, b, hb, cover, hpos, hq'⟩ := SharpExample.positive_parameters
    (show 2 ≤ d+1 by omega) (q := q) (by simpa only [Nat.cast_add, Nat.cast_one] using hq)
  obtain ⟨c, hc, ht, hm, avoid⟩ := SharpExample.family r hb
  obtain ⟨p, hp⟩ := reader d r b
  choose a ha using omit_one hd
  let i (e : ℕ) := index (a e)
  refine ⟨fun e => c (i e), fun e => hc.comp (.const (i e)) .id, fun e => ht (i e),
    fun e => hpos.trans_le (hm (i e)), fun e => hq'.trans (hm (i e)), p, ?_⟩
  intro y hy
  let k (e : ℕ) := block (row y e) r / b
  have lt (e) : k e < d+1 :=
    (Nat.div_lt_iff_lt_mul hb).mpr ((block_lt _ r).trans_le cover)
  have ne (e) : k e ≠ a e := by
    intro he
    apply avoid (i e) (row y e) (hy e)
    rw [show block (row y e) r / b = a e from he]
    exact index_spec _
  choose f hf hdnc hr using fun e => ha e _ (lt e) (ne e)
  exact ⟨f, ⟨hf, hdnc⟩, fun e => by rw [hp]; exact hr e⟩

end Positive_Trees
