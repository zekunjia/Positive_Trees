module

public import Positive_Trees.ProperOptimal

@[expose] public section

namespace Positive_Trees.Deficiency

open Encodable Nat.Partrec.Code
open Nat.Partrec (Code)

def answer (M : Machine) (p : Word) (n : ℕ) : Option Word :=
  (M n).bind fun a => if a.1 = p then some a.2 else none

private theorem answer_iff {M : Machine} {p v : Word} {n : ℕ} :
    v ∈ answer M p n ↔ M n = some (p, v) := by
  unfold answer
  cases M n with
  | none => simp
  | some a =>
    rcases a with ⟨q,w⟩
    by_cases h : q = p <;> simp [h]

/-- Search for the first enumeration of the input. -/
def run (M : Machine) (p : Word) : Part Word := Nat.rfindOpt (answer M p)

theorem run_partrec {M : Machine} (h : Computable M) : Partrec (run M) := by
  have a : Computable₂ (answer M) := by
    have check : Primrec₂ (fun (z : Word × ℕ) (u : Word × Word) =>
        if u.1 = z.1 then some u.2 else none) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.fst.comp .fst))
        (Primrec.option_some.comp (Primrec.snd.comp .snd)) (.const none)
    exact Computable.option_bind (h.comp .snd) check.to_comp
  exact Partrec.rfindOpt a

theorem run_iff {M : Machine} (h : Free M) {p v : Word} :
    v ∈ run M p ↔ Describes M p v := by
  have fromRun {w} (hw : w ∈ run M p) : Describes M p w := by
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hw
    exact ⟨n, answer_iff.mp hn⟩
  refine ⟨fromRun, fun hv => ?_⟩
  have hd : (run M p).Dom := by
    obtain ⟨n, hn⟩ := hv
    exact Nat.rfindOpt_dom.mpr ⟨n, v, answer_iff.mpr hn⟩
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hd
  rwa [← (Prod.mk.inj (h (fromRun hw) hv (List.prefix_refl p))).2]

/-- Enumerate a partial recursive function by finite simulation. -/
theorem enumerate_partrec {f : Word → Part Word} (hf : Partrec f) :
    ∃ N : Machine, Primrec N ∧ ∀ p v, Describes N p v ↔ v ∈ f p := by
  have h : Nat.Partrec (fun n => (f (Search.word n)).map encode) :=
    Partrec.nat_iff.mp (Partrec.map_encode_iff.mpr (hf.comp Search.pr_word.to_comp))
  obtain ⟨c, hc⟩ := exists_code.mp h
  let N : Machine := fun n =>
    (evaln n.unpair.2 c n.unpair.1).map fun k => (Search.word n.unpair.1, Search.word k)
  have he := primrec_evaln.comp (((Primrec.snd.comp Primrec.unpair).pair (.const c)).pair
    (Primrec.fst.comp Primrec.unpair))
  refine ⟨N, Primrec.option_map he ?_, fun p v => ?_⟩
  · exact ((Search.pr_word.comp (Primrec.fst.comp (Primrec.unpair.comp .fst))).pair
      (Search.pr_word.comp .snd)).to₂
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk, heq⟩ := Option.map_eq_some_iff.mp hn
    have hk' : k ∈ eval c n.unpair.1 := evaln_complete.mpr ⟨_, hk⟩
    rw [hc] at hk'
    obtain ⟨w, hw, rfl⟩ := (Part.mem_map_iff _).mp hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simpa only [Search.word_encode] using hw
  · intro hv
    have hh : encode v ∈ eval c (encode p) := by
      simp only [hc, Search.word_encode]
      exact (Part.mem_map_iff _).mpr ⟨v, hv, rfl⟩
    obtain ⟨m, hm⟩ := evaln_complete.mp hh
    change evaln m c (encode p) = some (encode v) at hm
    exact ⟨Nat.pair (encode p) m, by simp [N, hm]⟩

def PrefixFree (f : Word → Part Word) : Prop :=
  ∀ ⦃p q⦄, (f p).Dom → (f q).Dom → p <+: q → p = q

/-- Optimality stated directly for partial recursive functions on binary words. -/
structure OptimalFunction (f : Word → Part Word) : Prop where
  partrec : Partrec f
  free : PrefixFree f
  simulate : ∀ g : Word → Part Word, Partrec g → PrefixFree g →
    ∃ d, ∀ p v, v ∈ g p → ∃ q, v ∈ f q ∧ q.length ≤ p.length + d

private theorem free_iff {M : Machine} {f : Word → Part Word}
    (e : ∀ p v, Describes M p v ↔ v ∈ f p) : Free M ↔ PrefixFree f := by
  constructor
  · intro hf p q hp hq le
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hq
    exact (Prod.mk.inj (hf ((e _ _).mpr hv) ((e _ _).mpr hw) le)).1
  · intro hf p v q w hp hq le
    have hv := (e p v).mp hp
    have hw := (e q w).mp hq
    obtain rfl := hf (Part.dom_iff_mem.mpr ⟨_, hv⟩) (Part.dom_iff_mem.mpr ⟨_, hw⟩) le
    rw [Part.mem_unique hv hw]

theorem Optimal.function {M : Machine} (h : Optimal M) : OptimalFunction (run M) := by
  refine ⟨run_partrec h.computable, (free_iff (fun _ _ => (run_iff h.free).symm)).mp h.free, ?_⟩
  intro g hg hf
  obtain ⟨N, hn, he⟩ := enumerate_partrec hg
  obtain ⟨d, hd⟩ := h.simulate N hn.to_comp ((free_iff he).mpr hf)
  refine ⟨d, fun p v hv => ?_⟩
  obtain ⟨q, hq, hl⟩ := hd p v ((he p v).mpr hv)
  exact ⟨q, (run_iff h.free).mpr hq, hl⟩

theorem OptimalFunction.graph {f : Word → Part Word} (h : OptimalFunction f) :
    ∃ M, Optimal M ∧ ∀ p v, Describes M p v ↔ v ∈ f p := by
  obtain ⟨M, hm, he⟩ := enumerate_partrec h.partrec
  refine ⟨M, ⟨hm.to_comp, (free_iff he).mpr h.free, ?_⟩, he⟩
  intro N hn hf
  obtain ⟨d, hd⟩ := h.simulate (run N) (run_partrec hn)
    ((free_iff (fun _ _ => (run_iff hf).symm)).mp hf)
  refine ⟨d, fun p v hv => ?_⟩
  obtain ⟨q, hq, hl⟩ := hd p v ((run_iff hf).mpr hv)
  exact ⟨q, (he q v).mpr hq, hl⟩

theorem exists_optimal_function : ∃ f, OptimalFunction f := by
  obtain ⟨M, h⟩ := exists_optimal
  exact ⟨run M, h.function⟩

private def passes (i : ℕ) (t : Word) (a : Option (Word × Word)) : Prop :=
  (a.getD ([], [])).2 <+: t →
    (a.getD ([], [])).2.length ≤ (a.getD ([], [])).1.length + (i+1)

private instance (i : ℕ) (t : Word) (a : Option (Word × Word)) : Decidable (passes i t a) := by
  unfold passes
  infer_instance

private theorem passes_prim :
    PrimrecPred (fun z : (ℕ × Word) × Option (Word × Word) => passes z.1.1 z.1.2 z.2) := by
  have hp : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  have a : Primrec (fun z : (ℕ × Word) × Option (Word × Word) => z.2.getD ([], [])) :=
    Primrec.option_getD.comp .snd (.const ([], []))
  exact prim_imp (hp.comp (Primrec.snd.comp a) (Primrec.snd.comp .fst))
    (Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.snd.comp a))
      (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp a))
        (Primrec.succ.comp (Primrec.fst.comp .fst))))

private def check (M : Machine) (z : ℕ × Word) : ℕ → Bool
  | 0 => true
  | n+1 => if passes z.1 z.2 (M n) then check M z n else false

private theorem check_computable {M : Machine} (hc : Computable M) :
    Computable (fun z : ℕ × Word => check M z z.2.length) := by
  have step : Computable₂ (fun (z : ℕ × Word) (a : ℕ × Bool) =>
      if passes z.1 z.2 (M a.1) then a.2 else false) := by
    have p : Primrec (fun z : ((ℕ × Word) × Option (Word × Word)) × Bool =>
        if passes z.1.1.1 z.1.1.2 z.1.2 then z.2 else false) :=
      Primrec.ite (passes_prim.comp .fst) .snd (.const false)
    have arg : Computable (fun z : (ℕ × Word) × (ℕ × Bool) =>
        ((z.1, M z.2.1), z.2.2)) :=
      (Computable.fst.pair (hc.comp (Computable.fst.comp .snd))).pair (Computable.snd.comp .snd)
    exact (p.to_comp.comp arg).to₂
  apply (Computable.nat_rec (Primrec.list_length.to_comp.comp .snd) (.const true) step).of_eq
  intro z
  generalize z.2.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [check, ih]

private theorem check_iff (M : Machine) (i : ℕ) (t : Word) (n : ℕ) :
    check M (i, t) n = true ↔
      ∀ j < n, ∀ p v, M j = some (p, v) → v <+: t → v.length ≤ p.length + (i+1) := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    rw [check, Nat.forall_lt_succ_right, ← ih]
    cases he : M n with
    | none => simp [passes]
    | some a =>
      rcases a with ⟨p, v⟩
      simp [passes]
      rw [and_comm, imp_iff_not_or]

/-- One uniform algorithm decides membership for every bound. -/
theorem computable_trees {M : Machine} (hc : Computable M) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ ∀ i, unpack (c i) = tree M i := by
  refine ⟨fun i n => check M (i, Search.word n) (Search.word n).length,
    (check_computable hc).comp (Computable.fst.pair (Search.pr_word.to_comp.comp .snd)), ?_⟩
  intro i
  funext t
  simp only [unpack, Search.word_encode, check_iff, tree]

end Positive_Trees.Deficiency
