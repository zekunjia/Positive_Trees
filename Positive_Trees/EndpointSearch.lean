module

public import Positive_Trees.SharpSearch
public import Positive_Trees.FiniteDNC

@[expose] public section

namespace Positive_Trees.Sharp

open Packet.Program Nat.Partrec Nat.Partrec.Code Denumerable

abbrev SupportTest := ℕ → Word → ℕ → Prop

/-- In a row of known exact mass require a positive-mass certificate;
in other rows use the specified set of words. -/
def allowed (R : SupportTest) (w : Word) (t : ℕ) (B : Box) (v : Cell) : Prop :=
  ∀ j < v.length, if w.getD j false then R j (v.getD j []) t else v.getD j [] ∈ B.getD j []

private theorem allowed_prim {R : SupportTest}
    (hR : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t)) :
    PrimrecRel (fun v (p : Word × ℕ × Box) => allowed R p.1 p.2.1 p.2.2 v) := by
  have one : PrimrecRel (fun j (p : Cell × Word × ℕ × Box) =>
      if p.2.1.getD j false then R j (p.1.getD j []) p.2.2.1
      else p.1.getD j [] ∈ p.2.2.2.getD j []) := by
    have z : Primrec (fun p : ℕ × Cell × Word × ℕ × Box => p.2.2) := Primrec.snd.comp .snd
    have row := (Primrec.list_getD ([] : Word)).comp (Primrec.fst.comp
      (Primrec.snd (α := ℕ) (β := Cell × Word × ℕ × Box))) .fst
    have hw := Primrec.eq.comp ((Primrec.list_getD false).comp (Primrec.fst.comp z) .fst)
      (.const true)
    have hr := hR.comp (Primrec.fst.pair row) (Primrec.fst.comp (Primrec.snd.comp z))
    have hb := word_mem_prim.comp
      ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp z)) .fst) row
    refine ((hw.and hr).or (hw.not.and hb)).primrecRel.of_eq ?_
    intro j p
    split <;> simp_all
  apply (one.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .fst)) .id).primrecRel.of_eq
  simp [allowed]

def certificate (a : Code) (ps : Programs) (d : ℕ) (R : SupportTest)
    (w : Word) (e n i t : ℕ) : Prop :=
  i < d ∧ ∀ B ∈ boxes d n, ∃ v ∈ cells n, allowed R w t B v ∧ mark a ps i e v

private theorem certificate_prim (a : Code) (ps : Programs) (d : ℕ) {R : SupportTest}
    (hR : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t)) :
    PrimrecPred (fun p : Word × ℕ × ℕ => certificate a ps d R p.1 p.2.1
      p.2.2.unpair.1 p.2.2.unpair.2.unpair.1 p.2.2.unpair.2.unpair.2) := by
  have pn : Primrec (fun p : Word × ℕ × ℕ => p.2.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .snd))
  have pi : Primrec (fun p : Word × ℕ × ℕ => p.2.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp .snd))))
  have pt : Primrec (fun p : Word × ℕ × ℕ => p.2.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp .snd))))
  have one : PrimrecRel (fun v (p : Box × Word × ℕ × ℕ) =>
      allowed R p.2.1 p.2.2.2.unpair.2.unpair.2 p.1 v ∧
        mark a ps p.2.2.2.unpair.2.unpair.1 p.2.2.1 v) := by
    have z : Primrec (fun p : Cell × Box × Word × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
    exact (((allowed_prim hR).comp .fst ((Primrec.fst.comp z).pair
      ((pt.comp z).pair (Primrec.fst.comp .snd)))).and ((mark_prim a ps).comp .fst
        ((pi.comp z).pair (Primrec.fst.comp (Primrec.snd.comp z))))).primrecRel
  have box : PrimrecRel (fun B (p : Word × ℕ × ℕ) =>
      ∃ v ∈ cells p.2.2.unpair.1, allowed R p.1 p.2.2.unpair.2.unpair.2 B v ∧
        mark a ps p.2.2.unpair.2.unpair.1 p.2.1 v) :=
    (one.exists_mem_list.comp (cells_prim.comp (pn.comp .snd)) .id).primrecRel
  exact (Primrec.nat_lt.comp pi (.const d)).and
    (box.forall_mem_list.comp ((boxes_prim d).comp pn) .id)

private theorem choose_code {O : Tapes} {E : RealCode} (he : computes O E)
    (test : Word → ℕ → ℕ → Prop)
    (ht : PrimrecPred (fun p : Word × ℕ × ℕ => test p.1 p.2.1 p.2.2))
    (hex : ∀ e, ∃ z, test (seg E z.unpair.1) e z) :
    ∃ z, Total O z ∧ ∀ e, test (seg E (z e).unpair.1) e (z e) := by
  classical
  let step (k : ℕ) := if test (Search.word k.unpair.1) k.unpair.2.unpair.1 k.unpair.2.unpair.2
    then 0 else 1
  have hp : Primrec step :=
    Primrec.ite (ht.comp
      ((Search.pr_word.comp (Primrec.fst.comp Primrec.unpair)).pair
        (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))) (.const 0) (.const 1)
  let f (k : ℕ) := if test (seg E k.unpair.2.unpair.1) k.unpair.1 k.unpair.2 then 0 else 1
  have hf : Total O f := by
    have reads := (Packet.ArrayCheck.read_segment he).comp (Total.left.comp Total.right)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (reads.pair (Total.prim Primrec.id)))
    intro k
    simp [f, step]
  have ex (e) : ∃ z, f (Nat.pair e z) = 0 := by
    obtain ⟨z, hz⟩ := hex e
    exact ⟨z, by simp [f, hz]⟩
  refine ⟨_, Total.least hf ex, fun e => ?_⟩
  simpa [f] using Nat.find_spec (ex e)

/-- A non-PA oracle cannot make the selected marks avoid the ordinary diagonal. -/
theorem endpoint_diagonal {O : Tapes} {E : RealCode} {a : Code} {ps : Programs}
    {d : ℕ} {R : SupportTest} (hd : 2 ≤ d) (hn : ¬PADegree O) (he : computes O E)
    (hR : PrimrecRel (fun (p : ℕ × Word) t => R p.1 p.2 t))
    (h : ∀ e, ∃ n i t, certificate a ps d R (seg E n) e n i t) :
    ∃ e n i t, i ∈ eval (ofNat Code e) e ∧ certificate a ps d R (seg E n) e n i t := by
  classical
  let test (w : Word) (e z : ℕ) :=
    certificate a ps d R w e z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2
  have ex (e) : ∃ z, test (seg E z.unpair.1) e z := by
    obtain ⟨n, i, t, ht⟩ := h e
    exact ⟨Nat.pair n (Nat.pair i t), by simpa only [test, Nat.unpair_pair] using ht⟩
  obtain ⟨z, ht, hz⟩ := choose_code he test (certificate_prim a ps d hR) ex
  by_contra hbad
  apply hn
  apply (pa_iff_finite_dnc O hd).mpr
  refine ⟨fun e => (z e).unpair.2.unpair.1, Total.left.comp (Total.right.comp ht),
    fun e => (hz e).1, fun e hi => ?_⟩
  exact hbad ⟨e, (z e).unpair.1, _, (z e).unpair.2.unpair.2, hi, hz e⟩

end Positive_Trees.Sharp
