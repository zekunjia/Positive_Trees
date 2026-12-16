module

public import Positive_Trees.ExtractionThreshold

@[expose] public section

namespace Positive_Trees

namespace Individual

open Denumerable Nat.Partrec.Code DNCFamily Packet.Program MeasureTheory Fair
open Nat.Partrec (Code)

private def word (k : ℕ) : Word := seg (digits 3 k) 3

private def code (s : List ℕ) (n : ℕ) : Bool :=
  decide (∀ w ∈ s.map word, ¬ w <+: Search.word n)

private theorem code_computable (s : List ℕ) : Computable (code s) := by
  have hp : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  exact (hp.not.forall_mem_list.comp (.const (s.map word)) Search.pr_word).decide.to_comp

private theorem mem (s : List ℕ) (u : Word) :
    unpack (code s) u ↔ ∀ k ∈ s, ¬ word k <+: u := by
  simp [code, unpack]

private theorem closed (s : List ℕ) : Closed (unpack (code s)) := by
  intro u v h hv
  rw [mem] at hv ⊢
  exact fun k hk hp => hv k hk (hp.trans h)

private theorem avoids (s : List ℕ) (x : RealCode) (h : Path (unpack (code s)) x) :
    block x 3 ∉ s := by
  intro hk
  apply (mem s _).mp (h 3) _ hk
  have eq : seg x 3 = word (block x 3) := by
    simp [seg, List.ofFn_succ, block]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  rw [eq]

private theorem mass (s : List ℕ) (hs : s.length ≤ 3) :
    (5 : ℝ) / 8 ≤ μ.real {x | Path (unpack (code s)) x} := by
  let bad (j : Fin s.length) := cylinder (word (s.get j))
  have sub : {x | Path (unpack (code s)) x}ᶜ ⊆ ⋃ j, bad j := by
    intro x hx
    by_contra hn
    apply hx
    intro n
    refine (mem s _).mpr ?_
    intro k hk hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hk
    apply hn
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have le := hp.length_le
    rw [seg_length] at le
    exact (seg_take x le).symm.trans (List.prefix_iff_eq_take.mp hp).symm
  have h := (measureReal_mono (μ := μ) sub).trans (measureReal_iUnion_fintype_le bad)
  rw [probReal_compl_eq_one_sub (compact_paths _).isClosed.measurableSet] at h
  have hm (j) : μ.real (bad j) = 1 / (8 : ℝ) := by
    norm_num [bad, cylinder_mass, word]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [show (s.length : ℝ) ≤ 3 by exact_mod_cast hs]

/-- Classes 0–2 and 3–4 answer immediately; only 5–7 wait on the diagonal. -/
private def select (e k : ℕ) : Code :=
  if k < 3 then .succ else if k < 5 then .zero else ofNat Code e

private def answer (e k : ℕ) :=
  Part.map (fun z => if z = 0 then 1 else 0) (eval (select e k) e)

private theorem answer_partrec :
    Partrec (fun n : ℕ => answer n.unpair.1 n.unpair.2) := by
  have hs : Primrec (fun n : ℕ => select n.unpair.1 n.unpair.2) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp .unpair) (.const 3)) (.const Code.succ)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp .unpair) (.const 5)) (.const Code.zero)
        ((Primrec.ofNat Code).comp (Primrec.fst.comp .unpair)))
  have hm : Computable₂ (fun _ : ℕ => fun z : ℕ => if z = 0 then 1 else 0) :=
    (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (.const 1) (.const 0)).to_comp
  exact (eval_part.comp hs.to_comp (Computable.fst.comp .unpair)).map hm

private theorem good (e : ℕ) :
    ∃ s : List ℕ, s.length ≤ 3 ∧ ∀ k < 8, k ∉ s →
      ∃ b < 2, b ∉ eval (ofNat Code e) e ∧ b ∈ answer e k := by
  have hzero : eval Code.zero e = Part.some 0 := rfl
  by_cases h : (eval (ofNat Code e) e).Dom
  · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp h
    have hd := Part.eq_some_iff.mpr hz
    cases z with
    | zero =>
      refine ⟨[0, 1, 2], by decide, ?_⟩
      intro k _ hk
      simp at hk
      have h3 : ¬ k < 3 := by omega
      refine ⟨1, by decide, by simp [hd], ?_⟩
      by_cases h5 : k < 5 <;> simp [answer, select, h3, h5, hd, hzero]
    | succ z =>
      refine ⟨[3, 4], by decide, ?_⟩
      intro k _ hk
      simp at hk
      refine ⟨0, by decide, by simp [hd], ?_⟩
      by_cases h3 : k < 3
      · simp [answer, select, h3, eval]
      · simp [answer, select, h3, show ¬ k < 5 by omega, hd]
  · refine ⟨[5, 6, 7], by decide, ?_⟩
    intro k hk hbad
    simp at hbad
    have h5 : k < 5 := by omega
    by_cases h3 : k < 3
    · exact ⟨0, by decide, fun h0 => h (Part.dom_iff_mem.mpr ⟨_, h0⟩),
        by simp [answer, select, h3, eval]⟩
    · exact ⟨1, by decide, fun h1 => h (Part.dom_iff_mem.mpr ⟨_, h1⟩),
        by simp [answer, select, h3, h5, hzero]⟩

private theorem reader :
    ∃ p : Packet.Program ∅, ∀ y e, run y p e = answer e (block (row y e) 3) := by
  obtain ⟨r, hr⟩ := SharpExample.read_block 3
  have h : Nat.RecursiveIn (∅ : Tapes) (fun n => answer n.unpair.1 n.unpair.2) :=
    (Partrec.nat_iff.mp answer_partrec).recursiveIn
  obtain ⟨a, ha⟩ := compile_old h
  refine ⟨.comp a (.pair (.pair .left .right) r), ?_⟩
  intro y e
  simp only [run, hr, ha, ← Part.pure_eq_some, map_pure, pure_seq, pure_bind,
    Nat.pair_unpair, Nat.unpair_pair]

end Individual

open Individual DNCFamily in
/-- A nonuniform family of individually computable trees admits a single
binary DNC extractor even though each path set has measure at least 5/8. -/
theorem individual_trees_extractor :
    ∃ c : ℕ → RealCode, (∀ i, Computable (c i)) ∧ ¬ Computable₂ c ∧
      (∀ i, Closed (unpack (c i))) ∧
      (∀ i, (5 : ℝ) / 8 ≤ Fair.μ.real {x | Path (unpack (c i)) x}) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ i, Path (unpack (c i)) (row y i)) → ComputesBinaryDNC y p := by
  choose s hs hg using good
  obtain ⟨p, hp⟩ := reader
  let c := fun i => code (s i)
  have ht : ∀ i, Closed (unpack (c i)) := fun i => Individual.closed _
  have hm : ∀ i, (5 : ℝ) / 8 ≤ Fair.μ.real {x | Path (unpack (c i)) x} :=
    fun i => mass _ (hs i)
  have works (y : RealCode) (hy : ∀ i, Path (unpack (c i)) (row y i)) :
      ComputesBinaryDNC y p := by
    have h (i : ℕ) := hg i _ (block_lt (row y i) 3) (avoids _ _ (hy i))
    choose f hf hd he using h
    exact ⟨f, ⟨hf, hd⟩, fun i => by rw [hp]; exact he i⟩
  refine ⟨c, fun i => code_computable _, ?_, ht, hm, p, works⟩
  intro hc
  obtain ⟨y, hy, fail⟩ := no_finite_binary_dnc_of_half_lt hc ht
    (fun i => lt_of_lt_of_le (by norm_num) (hm i)) [p]
  exact fail p List.mem_cons_self (works y hy)

end Positive_Trees
