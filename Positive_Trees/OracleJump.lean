module

public import Positive_Trees.TableStage

@[expose] public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code Packet.Program

namespace Jump

def accepts (e i w s : ℕ) : Prop :=
  evaln s (ofNat Code e) (Nat.pair i w) = some 0

theorem accepts_prim : PrimrecPred (fun p : ℕ × ℕ × ℕ × ℕ =>
    accepts p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.eq.comp (primrec_evaln.comp
    (((Primrec.snd.comp (Primrec.snd.comp .snd)).pair ((Primrec.ofNat Code).comp .fst)).pair
      (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd)))))
    (.const (some 0))

def enumerates (X : RealCode) (e i : ℕ) : Prop :=
  ∃ n s, accepts e i (encode (seg X n)) s

theorem index {X : RealCode} {f : PF} (hf : Nat.RecursiveIn {tape X} f) :
    ∃ e, ∀ i, enumerates X e i ↔ 0 ∈ f i := by
  have he : insert (tape X) (∅ : Tapes) = {tape X} := by ext; simp
  obtain ⟨p, hp⟩ := complete (G := X) (O := ∅) (f := f) (he.symm ▸ hf)
  let a (k : ℕ) := Search.word k.unpair.2
  let test (k : ℕ) := if p.evalPrefix 0 (a k) (a k).length k.unpair.1 = some 0 then 0 else 1
  have ha : Primrec a := Search.pr_word.comp (Primrec.snd.comp .unpair)
  have ht : Primrec test :=
    Primrec.ite (Primrec.eq.comp
      (p.evalPrefix_prim (.const 0) ha (Primrec.list_length.comp ha)
        (Primrec.fst.comp .unpair)) (.const (some 0))) (.const 0) (.const 1)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp ht.to_comp.partrec)
  refine ⟨encode c, fun i => ?_⟩
  rw [← hp, run_prefix_iff Packet.RealTapes.empty]
  unfold enumerates accepts
  simp only [ofNat_encode, ← Option.mem_def, ← evaln_complete, hc, DNCFamily.snapshot_empty,
    test, a]
  simp

end Jump

/-- The diagonal of the universal enumeration of sets c.e. in X by prefix tests. -/
noncomputable def oracleJump (X : RealCode) : RealCode := by
  classical
  exact fun e => decide (Jump.enumerates X e e)

theorem oracleJump_iff (X : RealCode) (e : ℕ) :
    oracleJump X e = true ↔ Jump.enumerates X e e := by
  simp [oracleJump]

/-- No oracle decides its own jump. -/
theorem not_computes_jump (X : RealCode) : ¬computes {tape X} (oracleJump X) := by
  intro h
  obtain ⟨e, he⟩ := Jump.index h
  have hn := (oracleJump_iff X e).trans (he e)
  simp only [tape, Part.mem_some_iff] at hn
  cases hx : oracleJump X e <;> simp [hx] at hn

namespace Jump

theorem specialize (e : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ X i, oracleJump X (g i) = true ↔ enumerates X e i := by
  let a (k : ℕ) := Nat.pair k.unpair.1 k.unpair.2.unpair.2
  have ha : Primrec a := Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp .unpair)))
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp
    (eval_part.comp (.const (ofNat Code e)) ha.to_comp))
  refine ⟨fun i => encode (curry c i), Primrec.encode.comp (primrec₂_curry.comp (.const c) .id),
    fun X i => ?_⟩
  rw [oracleJump_iff]
  simp only [enumerates, accepts, ← Option.mem_def, ← evaln_complete, ofNat_encode,
    eval_curry, hc, a]
  simp

end Jump

/-- X is Turing reducible to its jump. -/
theorem jump_computes (X : RealCode) : computes {tape (oracleJump X)} X := by
  have hx : Total {tape X} (fun i => (X i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hp : Primrec (fun n : ℕ => if n = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  obtain ⟨e, he⟩ := Jump.index ((Total.prim hp).comp hx)
  obtain ⟨g, hg, hs⟩ := Jump.specialize e
  have eq (i) : oracleJump X (g i) = X i := by
    apply Bool.eq_iff_iff.mpr
    rw [hs, he]
    cases ht : X i <;> simp [ht]
  have self : Total {tape (oracleJump X)} (fun i => (oracleJump X i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  exact Nat.RecursiveIn.of_eq (self.comp (.prim hg)) (fun i => by simp [eq, tape])

/-- Every domain c.e. in X many-one reduces to the diagonal by a primitive recursive map. -/
theorem jump_complete {X : RealCode} {f : PF} (hf : Nat.RecursiveIn {tape X} f) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, (f i).Dom ↔ oracleJump X (g i) = true := by
  obtain ⟨e, he⟩ := Jump.index (Nat.RecursiveIn.comp .zero hf)
  obtain ⟨g, hg, hs⟩ := Jump.specialize e
  refine ⟨g, hg, fun i => ?_⟩
  rw [hs, he]
  change (f i).Dom ↔ 0 ∈ (f i).bind (fun _ => Part.some 0)
  rw [Part.mem_bind_iff, Part.dom_iff_mem]
  simp

/-- The jump is itself the domain of a partial computation relative to X. -/
theorem jump_ce (X : RealCode) :
    ∃ f : PF, Nat.RecursiveIn {tape X} f ∧ ∀ i, oracleJump X i = true ↔ (f i).Dom := by
  classical
  let input (k : ℕ) := Nat.pair k.unpair.1 (Nat.pair
    (encode (seg X k.unpair.2.unpair.1)) k.unpair.2.unpair.2)
  let test (p : ℕ) := if Jump.accepts p.unpair.1 p.unpair.1
    p.unpair.2.unpair.1 p.unpair.2.unpair.2 then 0 else 1
  have hp : Primrec test := by
    have a := Primrec.fst.comp Primrec.unpair
    have b := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.ite (Jump.accepts_prim.comp (a.pair (a.pair b))) (.const 0) (.const 1)
  have hx : computes {tape X} X := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hi : Total {tape X} input :=
    Total.left.pair (((Packet.ArrayCheck.read_segment hx).comp
      (Total.left.comp Total.right)).pair (Total.right.comp Total.right))
  refine ⟨_, Nat.RecursiveIn.rfind ((Total.prim hp).comp hi), fun i => ?_⟩
  rw [oracleJump_iff]
  let b (n : ℕ) := decide (test (input (Nat.pair i n)) = 0)
  change Jump.enumerates X i i ↔ (Nat.rfind b).Dom
  rw [Nat.rfind_dom]
  have spec (n) : b n = true ↔ Jump.accepts i i (encode (seg X n.unpair.1)) n.unpair.2 := by
    simp [b, input, test]
  constructor
  · rintro ⟨n, s, h⟩
    refine ⟨Nat.pair n s, ⟨trivial, (spec _).mpr ?_⟩, fun _ => trivial⟩
    simpa using h
  · rintro ⟨n, h, _⟩
    exact ⟨_, _, (spec n).mp h.2⟩

end Positive_Trees
