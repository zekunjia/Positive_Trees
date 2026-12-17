module

public import Positive_Trees.AdviceGame
public import Positive_Trees.TableStage

public section

namespace Positive_Trees.CompactGame

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code Packet Packet.Program List

private def trial (p : Query × Word) (s : ℕ) : Option ℕ :=
  let m := s.unpair.1.unpair.1
  let y := s.unpair.1.unpair.2
  if evaln s (ofNat Code p.1.1) (Nat.pair p.1.2 (Nat.pair (encode (p.2.take m)) y)) =
      some 0 then some y else none

private theorem trial_prim : Primrec₂ trial := by
  let f (z : (Query × Word) × ℕ) := z.2.unpair.1.unpair
  have hf : Primrec f := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))
  have hw : Primrec fun z : (Query × Word) × ℕ => z.1.2.take (f z).1 :=
    Primrec.list_take.comp (Primrec.fst.comp hf) (Primrec.snd.comp .fst)
  have hy : Primrec fun z : (Query × Word) × ℕ => (f z).2 := Primrec.snd.comp hf
  have eval : Primrec fun z : (Query × Word) × ℕ =>
      evaln z.2 (ofNat Code z.1.1.1)
        (Nat.pair z.1.1.2 (Nat.pair (encode (z.1.2.take (f z).1)) (f z).2)) :=
    primrec_evaln.comp ((Primrec.snd.pair
      ((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.fst.comp .fst)))).pair
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp .fst))
        (Primrec₂.natPair.comp (Primrec.encode.comp hw) hy)))
  exact (Primrec.ite (Primrec.eq.comp eval (.const (some 0)))
    (Primrec.option_some.comp hy) (.const none)).to₂

private def search (p : Query × Word) : ℕ → Option ℕ
  | 0 => none
  | n+1 => Option.casesOn (search p n) (trial p n) some

private theorem search_prim : Primrec₂ search := by
  let step (p : Query × Word) (z : ℕ × Option ℕ) : Option ℕ :=
    Option.casesOn z.2 (trial p z.1) some
  have hs : Primrec₂ step := (Primrec.option_casesOn (Primrec.snd.comp .snd)
    (trial_prim.comp .fst (Primrec.fst.comp .snd))
    (Primrec.option_some.comp .snd).to₂).to₂
  apply (Primrec.nat_rec (.const none) hs).of_eq
  intro p n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.rec_add_one, ih]; rfl

private theorem search_congr {q : Query} {v w : Word} (hp : v <+: w)
    {n : ℕ} (hn : n ≤ v.length) : search (q,v) n = search (q,w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : trial (q,v) n = trial (q,w) n := by
      obtain ⟨t,rfl⟩ := hp
      have hle := (Nat.unpair_left_le n.unpair.1).trans ((Nat.unpair_left_le n).trans
        ((Nat.le_succ n).trans hn))
      simp only [trial, take_append_of_le_length hle]
    rw [search, search, h, ih ((Nat.le_succ n).trans hn)]

private theorem search_stable {p : Query × Word} {m n b : ℕ}
    (hle : m ≤ n) (h : search p m = some b) : search p n = some b := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [search, ih]

private def finiteEval (q : Query) (w : Word) := search (q,w) w.length

private theorem finite_mono {q : Query} {v w : Word} {b : ℕ}
    (hp : v <+: w) (h : finiteEval q v = some b) : finiteEval q w = some b := by
  unfold finiteEval at *
  rw [search_congr hp le_rfl] at h
  exact search_stable hp.length_le h

/-- Dovetail finite tests for output certificates on oracle prefixes. -/
noncomputable def oracleEval : Eval := fun q x =>
  Nat.rfindOpt fun n => finiteEval q (seg x n)

def oracleSimulation : Simulation oracleEval where
  sim := finiteEval
  prim := (search_prim.comp .id (Primrec.list_length.comp .snd)).to₂
  mono := finite_mono
  spec _ x _ := Nat.rfindOpt_mono fun le => finite_mono (seg_mono x le)

private theorem found {p : Query × Word} {n y : ℕ} (h : search p n = some y) :
    ∃ s < n, trial p s = some y := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [search] at h
    cases eq : search p n with
    | none =>
      rw [eq] at h
      exact ⟨n, Nat.lt_succ_self _, h⟩
    | some b =>
      rw [eq] at h
      have he : some b = some y := h
      obtain ⟨s, hs, ht⟩ := ih (eq.trans he)
      exact ⟨s, Nat.lt_succ_of_lt hs, ht⟩

private theorem certified {e i y : ℕ} {x : RealCode} (h : y ∈ oracleEval (e,i) x) :
    ∃ n, 0 ∈ (ofNat Code e).eval (Nat.pair i (Nat.pair (encode (seg x n)) y)) := by
  obtain ⟨m,hm⟩ := (oracleSimulation.spec _ _ _).mp h
  change search ((e,i), seg x m) (seg x m).length = some y at hm
  rw [seg_length] at hm
  obtain ⟨s,hs,ht⟩ := found hm
  have le := (Nat.unpair_left_le s.unpair.1).trans ((Nat.unpair_left_le s).trans hs.le)
  simp only [trial, seg_take x le] at ht
  split at ht
  · rename_i hs'
    cases ht
    exact ⟨s.unpair.1.unpair.1, evaln_sound hs'⟩
  · contradiction

private theorem terminates {e i y n : ℕ} {x : RealCode}
    (h : 0 ∈ (ofNat Code e).eval (Nat.pair i (Nat.pair (encode (seg x n)) y))) :
    (oracleEval (e,i) x).Dom := by
  obtain ⟨t, ht⟩ := evaln_complete.mp h
  let s := Nat.pair (Nat.pair n y) t
  have hn : n ≤ s := le_trans (show n ≤ Nat.pair n y by
    simpa using Nat.unpair_left_le (Nat.pair n y)) (by simpa [s] using Nat.unpair_left_le s)
  have hc := evaln_mono (show t ≤ s by simpa [s] using Nat.unpair_right_le s) ht
  have hit : trial ((e,i), seg x (s+1)) s = some y := by
    simp only [trial, s, Nat.unpair_pair, seg_take x (Nat.le_succ_of_le hn)]
    exact ite_eq_left hc
  apply Part.dom_iff_mem.mpr
  suffices ∃ b, search ((e,i), seg x (s+1)) (s+1) = some b by
    obtain ⟨b,hb⟩ := this
    refine ⟨b,(oracleSimulation.spec _ _ _).mpr ⟨s+1, ?_⟩⟩
    change search ((e,i), seg x (s+1)) (seg x (s+1)).length = _
    rwa [seg_length]
  rw [search, hit]
  cases search ((e,i), seg x (s+1)) s <;> simp

/-- Every `Packet.Program ∅` has a single index valid for all inputs and oracles. -/
theorem oracle_index (p : Program ∅) :
    ∃ e : ℕ, ∀ x i, oracleEval (e,i) x = run x p i := by
  let w (z : ℕ) := Search.word z.unpair.2.unpair.1
  let test (z : ℕ) :=
    if p.evalPrefix 0 (w z) (w z).length z.unpair.1 = some z.unpair.2.unpair.2 then 0 else 1
  have hf : Primrec fun z : ℕ => z.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp .unpair)
  have hw : Primrec w := Search.pr_word.comp (Primrec.fst.comp hf)
  have ht : Primrec test := Primrec.ite (Primrec.eq.comp
    (p.evalPrefix_prim (.const 0) hw (Primrec.list_length.comp hw) (Primrec.fst.comp .unpair))
    (Primrec.option_some.comp (Primrec.snd.comp hf))) (.const 0) (.const 1)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp ht.to_comp.partrec)
  refine ⟨encode c, fun x i => ?_⟩
  have cert (y : ℕ) : y ∈ run x p i ↔
      ∃ n, 0 ∈ (ofNat Code (encode c)).eval (Nat.pair i (Nat.pair (encode (seg x n)) y)) := by
    rw [run_prefix_iff RealTapes.empty]
    simp [ofNat_encode, hc, test, w, DNCFamily.snapshot_empty]
  have sound {y : ℕ} (hy : y ∈ oracleEval (encode c,i) x) :=
    (cert y).mpr (certified hy)
  refine Part.ext fun y => ⟨sound, fun hy => ?_⟩
  obtain ⟨n,hn⟩ := (cert y).mp hy
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (terminates hn)
  exact Part.mem_unique (sound hb) hy ▸ hb

end Positive_Trees.CompactGame
