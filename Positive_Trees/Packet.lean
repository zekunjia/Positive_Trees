module

public import Positive_Trees.HitEnumeration
public import Positive_Trees.DerivativeTest
public import Positive_Trees.Average

@[expose] public section
namespace Positive_Trees.Packet

open Hit Small

def Coloring {t : ℕ} (C : RealCode → Fin t) : Prop :=
  ∀ c, Clopen {x | C x = c}

theorem constant {t : ℕ} (c : Fin t) : Coloring (fun _ => c) :=
  fun _ => ⟨0, fun _ _ _ => Iff.rfl⟩

def selection {n t : ℕ} (H : Set RealCode) (C : RealCode → Fin t) (z : Hit.Group n → Fin t) :
    Set RealCode := {x | x ∉ H ∧ z (bits n x) = C x}

noncomputable def failure (E : Family) (H : Set RealCode) (n : ℕ) {t : ℕ}
    (C : RealCode → Fin t) : Finset (Hit.Group n → Fin t) := by
  classical
  exact Finset.univ.filter (fun z => ¬ E (selection H C z))

def test (E : Family) (H : Set RealCode) (t p q n : ℕ) : ℕ → Prop
  | 0 => ∀ C : RealCode → Fin t, Coloring C →
      q * (failure E H n C).card < p * t^(2^n)
  | d+1 => ∀ s : ℕ, ∃ N, ∀ L ≥ N, ∀ A : Finset (Hit.Group L), A.card ≤ s →
      test E (remove H A) t p q n d

def passes (E : Family) (d : ℕ) : Prop :=
  ∀ t ≥ 2, ∀ p q : ℕ, 0 < p → p < q → ∃ N, ∀ n ≥ N, test E ∅ t p q n d

def upward (E : Family) : Prop :=
  ∀ U V, Clopen U → Clopen V → U ⊆ V → E U → E V

def invariant (S : Tree) (d : ℕ) (O : Tapes) : Prop :=
  ∀ E, upward E → enumerable O E → safe E S → ¬ passes E d

def RealTapes (O : Tapes) : Prop := ∀ f ∈ O, ∃ z, tape z = f

theorem RealTapes.empty : RealTapes ∅ := fun _ h => False.elim h

theorem RealTapes.adjoin {O : Tapes} (h : RealTapes O) (g : RealCode) :
    RealTapes (insert (tape g) O) := by
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | ho
  · exact ⟨g, rfl⟩
  · exact h f ho

def Extension (S : Tree) : Prop :=
  ∀ d O, O.Finite → RealTapes O → invariant S d O → ∀ T, Closed T → Positive T →
    ∃ g, ArraySolution T g ∧ invariant S (d+1) (insert (tape g) O)

theorem weaken {E : Family} {H : Set RealCode} {t p q n d : ℕ}
    (h : test E H t p q n (d+1)) : test E H t p q n d := by
  obtain ⟨L,hL⟩ := h 0
  have hm := hL L le_rfl ∅ le_rfl
  have e : remove H (∅ : Finset (Hit.Group L)) = H := by
    ext x
    simp [remove]
  rwa [e] at hm

theorem idle {S : Tree} {O : Tapes} {d : ℕ} (h : invariant S d O) :
    invariant S (d+1) O := by
  intro E u he hs hp
  apply h E u he hs
  intro t ht p q h0 h1
  obtain ⟨N,hN⟩ := hp t ht p q h0 h1
  exact ⟨N,fun n hn => weaken (hN n hn)⟩

theorem small_traces {E : Family} (h : passes E 0) (k : ℕ) :
    ∃ a, Valid k a ∧ E (region a) := by
  let t := 2^(k+4)
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ k+4 by omega)
  obtain ⟨N,hN⟩ := h t ht 1 t (by decide) (by omega)
  have fine : ∀ c : Fin t, t * (Average.fail E N t c).card < t^(2^N) := by
    intro c
    have eq : Average.fail E N t c = failure E ∅ N (fun _ => c) := by
      classical
      ext z
      simp [Average.mem_fail, failure, selection]
    rw [eq]
    simpa only [Nat.one_mul] using hN N le_rfl (fun _ => c) (constant c)
  obtain ⟨ws,hw,hl,he⟩ := Average.small_cover E N k fine
  exact ⟨(N,ws),⟨hw,hl⟩,he⟩

/-- For the computable tree `Small.code`, no computably enumerable upward family
of clopen sets meeting its path set passes the depth-zero tests. -/
theorem initial : invariant (unpack Small.code) 0 ∅ := by
  intro E _ he hs hp
  obtain ⟨f,hf,hv⟩ := trace_search he (small_traces hp)
  obtain ⟨k,hk⟩ := Small.avoid hf (fun k => (hv k).1)
  obtain ⟨x,hx,hh⟩ := hs _ (hv k).1.1 (hv k).2
  exact hk x hx hh

theorem hits_upward (K : Set RealCode) : upward (hits K) := by
  rintro U V _ _ sub ⟨x,hx,hU⟩
  exact ⟨x,hx,sub hU⟩

theorem hits_test (K H : Set RealCode) (t p q n d : ℕ) (ht : 2 ≤ t) :
    test (hits K) H t p q n d ↔ Hit.W K H t p q n d := by
  induction d generalizing H with
  | zero =>
    have he (C : RealCode → Fin t) :
        failure (hits K) H n C = Hit.failing K H n C := by
      classical
      ext z
      rw [failure,Finset.mem_filter,Hit.mem_failing,and_iff_right (Finset.mem_univ z)]
      change (¬∃ x ∈ K, x ∉ H ∧ z (bits n x) = C x) ↔ _
      exact ⟨fun h x hx hn eq => h ⟨x,hx,hn,eq⟩,
        fun h ⟨x,hx,hn,eq⟩ => h x hx hn eq⟩
    have pos : 0 < t := by omega
    simp only [test,he,Hit.W]
    exact (Hit.restricted_iff (K := K) (H := H) (n := n) (p := p) (q := q)
      pos Coloring ⟨⟨0,pos⟩,constant _⟩).trans (Hit.w0_iff pos).symm
  | succ d ih =>
    simp only [test, Hit.W, ih]

theorem hits_pass (K : Set RealCode) (d : ℕ) :
    passes (hits K) d ↔ (iterDeriv K d).Infinite := by
  rw [← iter_nonempty_iff, ← Hit.r_iff]
  constructor
  · intro h t ht p q hp hq
    obtain ⟨N,hN⟩ := h t ht p q hp hq
    exact ⟨N,fun n hn => (hits_test _ _ _ _ _ _ _ ht).mp (hN n hn)⟩
  · intro h t ht p q hp hq
    obtain ⟨N,hN⟩ := h t ht p q hp hq
    exact ⟨N,fun n hn => (hits_test _ _ _ _ _ _ _ ht).mpr (hN n hn)⟩

theorem rank {S : Tree} {O : Tapes} {d : ℕ} (h : invariant S d O) :
    RankBound S d O := by
  intro r hr _ sub he
  apply Set.not_infinite.mp
  intro hi
  apply h _ (hits_upward _) (hits_enumerable hr he) _ ((hits_pass _ _).mpr hi)
  rintro a _ ⟨x,hx,ha⟩
  exact ⟨x, fun n => sub _ (hx n), ha⟩

theorem excludes {S : Tree} {O : Tapes} {d : ℕ} (h : invariant S d O)
    (r : RealCode) (hr : r ∈ cone O) : ¬ PerfectInside S (unpack r) :=
  (rank h).excludes r hr

theorem model_step (extend : Extension (unpack Small.code)) :
    Step (fun d O => RealTapes O ∧ invariant (unpack Small.code) d O) := by
  refine ⟨⟨RealTapes.empty, initial⟩, fun _ _ h => ⟨h.1, idle h.2⟩, ?_⟩
  intro d O ho h T hc hp
  obtain ⟨g, hg, hi⟩ := extend d O ho h.1 h.2 T hc hp
  exact ⟨g, hg, h.1.adjoin g, hi⟩

/-- Assuming extension, a countable Turing ideal provides sequences of distinct
paths for every positive tree coded in the ideal. It contains `Small.code`
but no code for a perfect subtree of that tree. -/
theorem separation_witness (extend : Extension (unpack Small.code)) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ Small.code ∈ J ∧
      ∀ r ∈ J, ¬ PerfectInside (unpack Small.code) (unpack r) :=
  separation_witness_of_step (model_step extend) Small.code Small.code_computes
    (fun _ _ h => excludes h.2)

/-- Assuming extension, the sequence and perfect subtree principles separate
in a countable Turing ideal. -/
theorem separation (extend : Extension (unpack Small.code)) :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ ¬ PPlain J := by
  obtain ⟨J,hJ,hi,hm,mem,hex⟩ := separation_witness extend
  refine ⟨J,hJ,hi,hm,fun hP => ?_⟩
  obtain ⟨r,hr,hinside⟩ := hP Small.code mem Small.code_closed Small.code_positive
  exact hex r hr hinside

def EnumerableTree (O : Tapes) (U : Tree) : Prop :=
  ∃ f : PF, Nat.RecursiveIn O f ∧ ∀ σ, U σ ↔ ∃ j : ℕ, 1 ∈ f (Encodable.encode (σ,j))

namespace EnumerableTree

open Encodable

private def address (n : ℕ) : ℕ :=
  encode ((decodeTracePair n).1.2.getD (decodeTracePair n).2.unpair.1 [],
    (decodeTracePair n).2.unpair.2)

private def active (n : ℕ) : ℕ :=
  if (decodeTracePair n).2.unpair.1 < (decodeTracePair n).1.2.length then 1 else 0

private theorem address_prim : Primrec address := by
  have hw := Primrec.unpair.comp (Primrec.snd.comp decodeTracePair_prim)
  exact Primrec.encode.comp ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.fst.comp decodeTracePair_prim)) (Primrec.fst.comp hw) |>.pair
    (Primrec.snd.comp hw))

private theorem active_prim : Primrec active :=
  Primrec.ite (Primrec.nat_lt.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp decodeTracePair_prim)))
    (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp decodeTracePair_prim))))
    (.const 1) (.const 0)

private def check (f : PF) : PF := fun n => Part.map (active n * ·) (f (address n))

private theorem check_recursive {O : Tapes} {f : PF} (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O (check f) := by
  have mul : Primrec (fun n : ℕ => n.unpair.1 * n.unpair.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have a := (Primrec.nat_iff.mp active_prim).recursiveIn (O := O)
  have i := (Primrec.nat_iff.mp address_prim).recursiveIn (O := O)
  have m := (Primrec.nat_iff.mp mul).recursiveIn (O := O)
  apply (m.comp (a.pair (hf.comp i))).of_eq
  intro n
  have hs (u : ℕ → ℕ) (v : Part ℕ) : (Part.some u <*> v) = Part.map u v := by
    change (pure u <*> v : Part ℕ) = _
    rw [pure_seq]
    rfl
  simp [check, hs, Part.bind_some_eq_map, Part.map_map, Function.comp_def]

private theorem check_spec (f : PF) (a : Trace) (k : ℕ) :
    1 ∈ check f (encode (a,k)) ↔ k.unpair.1 < a.2.length ∧
      1 ∈ f (encode (a.2.getD k.unpair.1 [], k.unpair.2)) := by
  simp only [check, active, address, decodeTracePair, encodek, Option.getD_some,
    Part.mem_map_iff]
  split <;> simp_all

theorem hits_enumerable {O : Tapes} {U : Tree} (hu : EnumerableTree O U)
    (he : ∀ σ, U σ → ∃ x, Path U x ∧ x ∈ cylinder σ) :
    enumerable O (hits {x | Path U x}) := by
  obtain ⟨f, hf, hU⟩ := hu
  refine ⟨check f, check_recursive hf, fun a ha => ?_⟩
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (show seg x a.1 ∈ a.2 from hm)
    obtain ⟨j, hj⟩ := (hU _).mp (hx a.1)
    refine ⟨Nat.pair i j, (check_spec _ _ _).mpr ?_⟩
    rw [Nat.unpair_pair]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, eq]
    exact ⟨hi, hj⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hi, hj⟩ := (check_spec _ _ _).mp hk
    have hw := (hU _).mpr ⟨_, hj⟩
    have mem : a.2.getD k.unpair.1 [] ∈ a.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨x, hx, hc⟩ := he _ hw
    change seg x (a.2.getD k.unpair.1 []).length = _ at hc
    rw [ha _ mem] at hc
    exact ⟨x, hx, show seg x a.1 ∈ a.2 from hc.symm ▸ mem⟩

end EnumerableTree

/-- Under the invariant at depth `d`, the path set of a pruned tree enumerable relative
to `O` has finite `d`th derivative if all its paths lie in the path set of `S`. -/
theorem rank_ce {S U : Tree} {O : Tapes} {d : ℕ} (h : invariant S d O)
    (hu : EnumerableTree O U) (he : ∀ σ, U σ → ∃ x, Path U x ∧ x ∈ cylinder σ)
    (sub : ∀ x, Path U x → Path S x) :
    (iterDeriv {x | Path U x} d).Finite := by
  apply Set.not_infinite.mp
  intro hi
  apply h _ (hits_upward _) (hu.hits_enumerable he) _ ((hits_pass _ _).mpr hi)
  rintro a _ ⟨x, hx, ha⟩
  exact ⟨x, sub x hx, ha⟩

end Positive_Trees.Packet
