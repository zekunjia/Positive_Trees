module

public import Positive_Trees.JumpBounds
public import Positive_Trees.FiniteBits

public section

namespace Positive_Trees.Flexible

open Encodable

private theorem certificates {Z : RealCode} (hz : IsPi02 (fun i => !(Z i)))
    (hk : computes {tape Z} halting) :
    ∃ g f : ℕ → ℕ, Total {tape Z} g ∧ Total {tape halting} f ∧
      (∀ i, g i ≠ 0 ↔ Z i = true) ∧
      ∀ i v, v = g i ↔ ∀ j, f (Nat.pair i (Nat.pair v j)) ≠ 0 := by
  obtain ⟨r, hr, h⟩ := pi02_forall hz
  have hz0 (i) : Z i = false ↔ ∀ j, r (Nat.pair i j) ≠ 0 := by simpa using h i
  have hr' : Total {tape Z} r := lift_computation hk hr
  let t (p : ℕ) := if Z p.unpair.1 then r p else 0
  have self : Total {tape Z} (fun i => (Z i).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have ht : Total {tape Z} t := by
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 1 then p.unpair.2 else 0) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 1))
        (Primrec.snd.comp .unpair) (.const 0)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((self.comp .left).pair hr'))
    intro p
    simp [t]
  have ex (i : ℕ) : ∃ j, t (Nat.pair i j) = 0 := by
    cases hi : Z i
    · exact ⟨0, by simp [t, hi]⟩
    · have hn := mt (hz0 i).mpr (by simp [hi])
      simpa [t, hi] using hn
  let g (i) := if Z i then Nat.find (ex i) + 1 else 0
  have hg : Total {tape Z} g := by
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 1 then p.unpair.2 + 1 else 0) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 1))
        (Primrec.succ.comp (Primrec.snd.comp .unpair)) (.const 0)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (self.pair (Total.least ht ex)))
    intro p
    simp [g]
  let check (v j a b : ℕ) := if v = 0 ∨ j < v-1 then a else if b = 0 then 1 else 0
  let f (p : ℕ) := check p.unpair.2.unpair.1 p.unpair.2.unpair.2
    (r (Nat.pair p.unpair.1 p.unpair.2.unpair.2))
    (r (Nat.pair p.unpair.1 (p.unpair.2.unpair.1 - 1)))
  have hf : Total {tape halting} f := by
    have hp : Primrec (fun p : ℕ => check p.unpair.1.unpair.1 p.unpair.1.unpair.2
        p.unpair.2.unpair.1 p.unpair.2.unpair.2) := by
      have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      have u := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
      exact Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp l) (.const 0)).or
        (Primrec.nat_lt.comp (Primrec.snd.comp l)
          (Primrec.nat_sub.comp (Primrec.fst.comp l) (.const 1))))
        (Primrec.fst.comp u) (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp u) (.const 0))
          (.const 1) (.const 0))
    have pred : Primrec (fun n : ℕ => n - 1) := Primrec.nat_sub.comp .id (.const 1)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (Total.right.pair
      ((hr.comp (.pair .left (.comp .right .right))).pair
        (hr.comp (.pair .left ((Total.prim pred).comp (.comp .left .right)))))))
    intro p
    simp [f]
  refine ⟨g, f, hg, hf, fun i => by simp [g], fun i v => ?_⟩
  cases v with
  | zero => simp [g, f, check, ← hz0]
  | succ k =>
    have eq : (∀ j, f (Nat.pair i (Nat.pair (k+1) j)) ≠ 0) ↔
        r (Nat.pair i k) = 0 ∧ ∀ j < k, r (Nat.pair i j) ≠ 0 := by
      constructor
      · intro h'
        refine ⟨by simpa [f, check] using h' k, fun j hj => ?_⟩
        simpa [f, check, hj] using h' j
      · rintro ⟨hk', hj⟩ j
        by_cases hlt : j < k
        · simpa [f, check, hlt] using hj j hlt
        · simp [f, check, hlt, hk']
    rw [eq]
    cases hi : Z i
    · simp [g, hi, (hz0 i).mp hi k]
    · simp only [g, hi, ite_true, Nat.succ.injEq]
      constructor
      · rintro rfl
        exact ⟨by simpa [t, hi] using Nat.find_spec (ex i),
          fun j hj => by simpa [t, hi] using Nat.find_min (ex i) hj⟩
      · rintro ⟨hk', hj⟩
        apply le_antisymm _ (Nat.find_min' _ (by simp [t, hi, hk']))
        exact le_of_not_gt fun hlt =>
          hj _ hlt (by simpa [t, hi] using Nat.find_spec (ex i))

private def unpackList (a : ℕ) : List ℕ := (decode a).getD []

private theorem unpackList_prim : Primrec unpackList :=
  Primrec.option_getD.comp .decode (.const [])

@[simp] private theorem unpackList_encode (l : List ℕ) : unpackList (encode l) = l := by
  simp [unpackList]

private def initial (g : ℕ → ℕ) (n : ℕ) := encode ((List.range n).map g)

private theorem initial_total {O : Tapes} {g : ℕ → ℕ} (hg : Total O g) :
    Total O (initial g) := by
  let step (p : ℕ) := encode ((unpackList p) ++ [g (unpackList p).length])
  have ht : Total O step := by
    have hp : Primrec (fun p : ℕ => encode ((unpackList p.unpair.1) ++ [p.unpair.2])) :=
      Primrec.encode.comp (Primrec.list_concat.comp
        (unpackList_prim.comp (Primrec.fst.comp .unpair)) (Primrec.snd.comp .unpair))
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair
      (hg.comp (.prim (Primrec.list_length.comp unpackList_prim)))))
    intro p
    simp [step]
  apply Nat.RecursiveIn.of_eq (ht.iterate.comp ((Total.const (encode ([] : List ℕ))).pair
    (Total.prim .id)))
  intro p
  simp only [Nat.unpair_pair, id, Part.some_inj]
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [initial, step, List.range_succ]

private def graph (g : ℕ → ℕ) : RealCode :=
  fun p => decide (p.unpair.2 = initial g p.unpair.1)

private theorem graph_total {O : Tapes} {g : ℕ → ℕ} (hg : Total O g) :
    computes O (graph g) := by
  have hp : Primrec (fun p : ℕ => (decide (p.unpair.2 = p.unpair.1)).toNat) :=
    (Primrec.dom_bool Bool.toNat).comp (Primrec.eq.comp
      (Primrec.snd.comp .unpair) (Primrec.fst.comp .unpair)).decide
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
    (((initial_total hg).comp .left).pair .right))
  intro p
  simp [tape, graph]

private theorem graph_pi02 {g f : ℕ → ℕ} (hf : Total {tape halting} f)
    (hc : ∀ i v, v = g i ↔ ∀ j, f (Nat.pair i (Nat.pair v j)) ≠ 0) :
    IsPi02 (graph g) := by
  let query (p : ℕ) := Nat.pair p.unpair.2.unpair.1
    (Nat.pair ((unpackList p.unpair.1.unpair.2).getD p.unpair.2.unpair.1 0) p.unpair.2.unpair.2)
  have hq : Primrec query := by
    have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
    have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec₂.natPair.comp (Primrec.fst.comp r) (Primrec₂.natPair.comp
      ((Primrec.list_getD 0).comp (unpackList_prim.comp (Primrec.snd.comp l))
        (Primrec.fst.comp r)) (Primrec.snd.comp r))
  let guard (p q : ℕ) := if encode (unpackList p.unpair.1.unpair.2) = p.unpair.1.unpair.2 ∧
      (unpackList p.unpair.1.unpair.2).length = p.unpair.1.unpair.1 then
    if p.unpair.2.unpair.1 < p.unpair.1.unpair.1 then q else 1 else 0
  have hp : Primrec (fun p : ℕ => guard p.unpair.1 p.unpair.2) := by
    have t := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
    have l := Primrec.unpair.comp (Primrec.fst.comp t)
    have r := Primrec.unpair.comp (Primrec.snd.comp t)
    have a := unpackList_prim.comp (Primrec.snd.comp l)
    exact Primrec.ite ((Primrec.eq.comp (Primrec.encode.comp a) (Primrec.snd.comp l)).and
      (Primrec.eq.comp (Primrec.list_length.comp a) (Primrec.fst.comp l)))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp r) (Primrec.fst.comp l))
        (Primrec.snd.comp .unpair) (.const 1)) (.const 0)
  have ht : Total {tape halting} (fun p => guard p (f (query p))) := by
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair (hf.comp (.prim hq))))
    intro p
    simp
  apply pi02_of_forall ht
  intro p
  rw [graph, decide_eq_true_eq]
  simp only [guard, query, Nat.unpair_pair, initial]
  constructor
  · intro h j
    rw [h]
    simp only [unpackList_encode, List.length_map, List.length_range, and_self, ite_true]
    split
    next hi =>
      apply (hc _ _).mp _ j.unpair.2
      simp [List.getD_eq_getElem?_getD, hi]
    · simp
  · intro h
    have canon : encode (unpackList p.unpair.2) = p.unpair.2 ∧
        (unpackList p.unpair.2).length = p.unpair.1 := by
      by_contra hn
      exact h 0 (ite_eq_right hn)
    refine canon.1.symm.trans (congrArg encode ?_)
    apply List.ext_getElem (by simp [canon.2])
    intro i hi _
    have hlt : i < p.unpair.1 := hi.trans_eq canon.2
    simp only [List.getElem_map, List.getElem_range]
    apply (hc _ _).mpr
    intro j
    simpa [canon.1, canon.2, hlt, List.getD_eq_getElem?_getD, hi] using h (Nat.pair i j)

theorem find_entry {Y : RealCode} {P : ℕ → ℕ → Prop} (hp : PrimrecRel P)
    (h : ∀ i, ∃ p, Y p = true ∧ P i p.unpair.1) :
    ∃ w, Total {tape Y} w ∧ ∀ i, Y (w i) = true ∧ P i (w i).unpair.1 := by
  classical
  let q (k : ℕ) := if Y k.unpair.2 = true ∧ P k.unpair.1 k.unpair.2.unpair.1 then 0 else 1
  have ht : Total {tape Y} q := by
    have self : Total {tape Y} (fun i => (Y i).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    have pr : Primrec (fun k : ℕ => if k.unpair.2 = 1 ∧
        P k.unpair.1.unpair.1 k.unpair.1.unpair.2.unpair.1 then 0 else 1) := by
      have x := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      exact Primrec.ite ((Primrec.eq.comp (Primrec.snd.comp .unpair) (.const 1)).and
        (hp.comp (Primrec.fst.comp x)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp x))))) (.const 0) (.const 1)
    apply Nat.RecursiveIn.of_eq ((Total.prim pr).comp ((Total.prim .id).pair (self.comp .right)))
    intro k
    simp [q]
  have ex (i) : ∃ p, q (Nat.pair i p) = 0 := by simpa [q] using h i
  exact ⟨_, Total.least ht ex, fun i => by simpa [q] using Nat.find_spec (ex i)⟩

private theorem reads_graph {g : ℕ → ℕ} {Z Y : RealCode}
    (hz : ∀ i, g i ≠ 0 ↔ Z i = true)
    (h : ∀ i, Y i = true → graph g i = true) (hi : {i | Y i = true}.Infinite) :
    computes {tape Y} Z := by
  have ex (i) : ∃ p, Y p = true ∧ i < p.unpair.1 := by
    obtain ⟨p, hp, hn⟩ := hi.exists_notMem_finset
      ((Finset.range (i+1)).image (fun n => Nat.pair n (initial g n)))
    refine ⟨p, hp, lt_of_not_ge fun hle => hn ?_⟩
    have he := of_decide_eq_true (h p hp)
    refine Finset.mem_image.mpr ⟨p.unpair.1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← he, Nat.pair_unpair]
  obtain ⟨w, hw, hspec⟩ := find_entry Primrec.nat_lt ex
  have pr : Primrec (fun p : ℕ =>
      if (unpackList p.unpair.2).getD p.unpair.1 0 = 0 then 0 else 1) :=
    Primrec.ite (Primrec.eq.comp ((Primrec.list_getD 0).comp
      (unpackList_prim.comp (Primrec.snd.comp .unpair)) (Primrec.fst.comp .unpair)) (.const 0))
      (.const 0) (.const 1)
  apply Nat.RecursiveIn.of_eq ((Total.prim pr).comp ((Total.prim .id).pair (.comp .right hw)))
  intro i
  obtain ⟨hy, hlt⟩ := hspec i
  have he := of_decide_eq_true (h _ hy)
  simp [tape, he, initial, List.getD_eq_getElem?_getD, hlt]
  specialize hz i
  cases hb : Z i <;> simp [hb] at hz <;> simp [hz]

/-- A Σ⁰₂ set computing the halting set computes a Π⁰₂ graph of a total function,
and every infinite subset of the graph computes the original set. -/
theorem introreducible_graph {Z : RealCode} (hz : IsPi02 (fun i => !(Z i)))
    (hk : computes {tape Z} halting) :
    ∃ D : RealCode, IsPi02 D ∧ computes {tape Z} D ∧
      (∀ n, ∃! k, D (Nat.pair n k) = true) ∧
      ∀ Y : RealCode, (∀ i, Y i = true → D i = true) →
        {i | Y i = true}.Infinite → computes {tape Y} Z := by
  obtain ⟨g, f, hg, hf, hb, hc⟩ := certificates hz hk
  refine ⟨graph g, graph_pi02 hf hc, graph_total hg, fun n => ?_, fun _ => reads_graph hb⟩
  exact ⟨initial g n, by simp [graph], fun k h => by simpa [graph] using h⟩

end Positive_Trees.Flexible
