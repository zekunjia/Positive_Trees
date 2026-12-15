module

public import Positive_Trees.Relative
public import Positive_Trees.Classification

@[expose] public section
namespace Positive_Trees
namespace Search
open Encodable List

def word (a : ℕ) : Word := (decode a).getD []
@[simp] theorem word_encode (s : Word) : word (encode s) = s := by simp [word, encodek]

theorem pr_word : Primrec word := Primrec.option_getD.comp .decode (.const [])

def child (b : Bool) (n : ℕ) := encode (word n ++ [b])

theorem pr_child (b : Bool) : Primrec (child b) :=
  Primrec.encode.comp (Primrec.list_append.comp pr_word (.const [b]))

def prefixOk (n : ℕ) : ℕ :=
  if word n.unpair.1 = (word n.unpair.2).take (word n.unpair.1).length then 1 else 0

theorem pr_prefix : Primrec prefixOk := by
  have l := pr_word.comp (Primrec.fst.comp Primrec.unpair)
  have r := pr_word.comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec.ite (Primrec.eq.comp l (Primrec.list_take.comp (Primrec.list_length.comp l) r))
    (.const 1) (.const 0)

def decideSplit (p : ℕ) : ℕ :=
  if p.unpair.1 = 0 ∨ p.unpair.2 = Nat.pair 1 (Nat.pair 1 1) then 0 else 1

theorem pr_decideSplit : Primrec decideSplit :=
  Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 0)).or
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const (Nat.pair 1 (Nat.pair 1 1)))))
    (.const 0) (.const 1)

def test (r : RealCode) (n : ℕ) : ℕ :=
  decideSplit (Nat.pair (r (encode (word n.unpair.1))).toNat
    (Nat.pair (prefixOk n) (Nat.pair (r (child false n.unpair.2)).toNat
      (r (child true n.unpair.2)).toNat)))

variable {r : RealCode} {O : Tapes}

theorem test_total (hr : computes O r) : Total O (test r) := by
  have a : Total O (fun n => (r n).toNat) := hr
  have c (b : Bool) := a.comp ((Total.prim (pr_child b)).comp Total.right)
  exact (Total.prim pr_decideSplit).comp
    ((a.comp ((Total.prim (Primrec.encode.comp pr_word)).comp Total.left)).pair
      ((Total.prim pr_prefix).pair ((c false).pair (c true))))

theorem spec {a : ℕ} (ha : unpack r (word a)) (k : ℕ) :
    test r (Nat.pair a k) = 0 ↔
      word a <+: word k ∧ unpack r (word k ++ [false]) ∧ unpack r (word k ++ [true]) := by
  unfold unpack at *
  simp [test, decideSplit, child, prefixOk, ha, Nat.pair_eq_pair, prefix_iff_eq_take]

theorem terminates (hp : Perfect (unpack r)) (a : ℕ) :
    ∃ k, test r (Nat.pair a k) = 0 := by
  by_cases h : unpack r (word a)
  · obtain ⟨s,hp',hl,hr⟩ := hp.2.2 _ h
    exact ⟨encode s, (spec h _).mpr (by simpa using And.intro hp' (And.intro hl hr))⟩
  · unfold unpack at h
    exact ⟨0, by simp [test, decideSplit, Bool.eq_false_iff.mpr h]⟩

noncomputable def go (hp : Perfect (unpack r)) (b : Bool) (a : ℕ) :=
  child b (Nat.find (terminates hp a))

theorem go_total (hr : computes O r) (hp : Perfect (unpack r)) (b : Bool) :
    Total O (go hp b) := (Total.prim (pr_child b)).comp ((test_total hr).least (terminates hp))

theorem go_code (hp : Perfect (unpack r)) (b : Bool) {s : Word} (hs : unpack r s) :
    go hp b (encode s) = encode (fork (unpack r) s ++ [b]) := by
  classical
  have hs' : unpack r (word (encode s)) := by simpa
  have iff' (k : ℕ) : test r (Nat.pair (encode s) k) = 0 ↔
      s <+: word k ∧ unpack r (word k ++ [false]) ∧ unpack r (word k ++ [true]) := by
    simpa using spec hs' k
  unfold go child fork
  dsimp only
  split
  next h =>
    have eq : Nat.find (terminates hp (encode s)) = Nat.find h :=
      le_antisymm (Nat.find_min' _ ((iff' _).mpr (Nat.find_spec h)))
        (Nat.find_min' h ((iff' _).mp (Nat.find_spec (terminates hp (encode s)))))
    rw [eq]
    rfl
  next h =>
    obtain ⟨n,hn⟩ := terminates hp (encode s)
    exact (h ⟨n,(iff' _).mp hn⟩).elim

theorem iter_code (hp : Perfect (unpack r)) {s : Word} (hs : unpack r s) (n : ℕ) :
    (go hp false)^[n] (encode s) = encode (chain (leftStep (unpack r)) s n) ∧
    unpack r (chain (leftStep (unpack r)) s n) := by
  induction n with
  | zero => exact ⟨rfl, hs⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih.1, go_code hp false ih.2]
    exact ⟨rfl, (fork_spec hp ih.2).2.1⟩

def output (n : ℕ) : ℕ :=
  ((word n.unpair.1).getD n.unpair.2 false).toNat

theorem pr_output : Primrec output :=
  (Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp
    (pr_word.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair))

theorem pathTable_computes (hr : computes O r) (hp : Perfect (unpack r)) :
    computes O (pathTable (unpack r)) := by
  have it := Total.iterate (go_total hr hp false)
  have sideCode := (go_total hr hp true).comp (it.comp ((Total.const (encode ([] : Word))).pair
    Total.left))
  have tailCode := it.comp (sideCode.pair ((Total.prim Primrec.succ).comp Total.right))
  have program := (Total.prim pr_output).comp (tailCode.pair Total.right)
  apply Nat.RecursiveIn.of_eq program
  intro n
  have main := iter_code hp hp.1 n.unpair.1
  have arm := iter_code hp (fork_spec hp main.2).2.2 (n.unpair.2+1)
  simp only [output, Nat.unpair_pair, main.1, go_code hp true main.2, arm.1, word_encode]
  rfl

end Search

theorem row_computes {O : Tapes} {g : RealCode} (h : computes O g) (i : ℕ) :
    computes O (row g i) :=
  Total.comp (f := fun n => (g n).toNat) h ((Total.const i).pair (Total.prim Primrec.id))

theorem IsIdeal.reduction {J : Set RealCode} (hj : IsIdeal J)
    {x y : RealCode} (hx : x ∈ J) (h : computes {tape x} y) : y ∈ J := by
  apply hj {x} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hx)
  rw [Set.image_singleton]
  exact h

theorem Domain.extraction_of_ideal {J : Set RealCode} (hj : IsIdeal J) :
    (fromCodes J).Extraction := by
  constructor
  · intro g hg
    exact hj.reduction hg (row_computes (.oracle _ (Set.mem_singleton _)) 0)
  · rintro _ ⟨r, hr, rfl⟩ hp
    exact hj.reduction hr (Search.pathTable_computes (.oracle _ (Set.mem_singleton _)) hp)

/-- In a Turing ideal, the existence of perfect subtrees of all positive trees implies
the existence of coded sequences of pairwise distinct paths through them. -/
theorem PPlain.minus {J : Set RealCode} (p : PPlain J) (hj : IsIdeal J) : PMinus J :=
  (Domain.fromCodes_minus J).mp (((Domain.fromCodes_plain J).mpr p).minus
    (Domain.extraction_of_ideal hj))

/-- Reading row zero of a coded sequence gives a path in the same Turing ideal. -/
theorem PMinus.one {J : Set RealCode} (p : PMinus J) (hj : IsIdeal J) :
    (Domain.fromCodes J).One Positive :=
  ((Domain.fromCodes_minus J).mpr p).one (Domain.extraction_of_ideal hj)

end Positive_Trees
