module

public import Positive_Trees.SeparatorBoxes
public import Positive_Trees.SharpCover

@[expose] public section

namespace Positive_Trees.Separator

open Sharp Packet.Program Nat.Partrec Nat.Partrec.Code Encodable

def seen (a : Code) (n j t : ℕ) := ∃ w ∈ Density.words n, flagged a j t w

private theorem flagged_prim (a : Code) :
    PrimrecRel (fun w (p : ℕ × ℕ) => flagged a p.1 p.2 w) := by
  have step : PrimrecRel (fun k (p : Word × ℕ × ℕ) =>
      evaln p.2.2 a (Nat.pair p.2.1 (encode (p.1 ++ Search.word k))) = some (encode false)) := by
    have u : Primrec (fun z : ℕ × Word × ℕ × ℕ => z.2.2) := Primrec.snd.comp .snd
    exact Primrec.eq.comp (primrec_evaln.comp
      (((Primrec.snd.comp u).pair (.const a)).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp u) (Primrec.encode.comp
          (Primrec.list_append.comp (Primrec.fst.comp .snd) (Search.pr_word.comp .fst))))))
      (.const (some (encode false)))
  exact (step.exists_mem_list.comp (Primrec.list_range.comp
    (Primrec.snd.comp .snd)) .id).primrecRel

theorem seen_prim (a : Code) : PrimrecPred (fun p : ℕ × ℕ × ℕ => seen a p.1 p.2.1 p.2.2) :=
  (flagged_prim a).exists_mem_list.comp (words_prim.comp .fst) .snd

private theorem eligible_prim (a : Code) (d : ℕ) :
    PrimrecRel (fun A (p : ℕ × ℕ × ℕ) => eligible a d p.1 p.2.1 p.2.2 A) := by
  classical
  have excl : PrimrecRel (fun w (p : List Word × ℕ × ℕ × ℕ) =>
      flagged a p.2.2.1 p.2.2.2 w → w ∉ p.1) :=
    prim_imp ((flagged_prim a).comp .fst (Primrec.snd.comp (Primrec.snd.comp .snd)))
      (word_mem_prim.comp (Primrec.fst.comp .snd) .fst).not
  have n : Primrec (fun p : List Word × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp .snd
  have eq : PrimrecRel (fun (A : List Word) (p : ℕ × ℕ × ℕ) =>
      (d-1) * 2^p.1 = d * width (fun w => w ∈ A) p.1) := by
    refine (Primrec.eq.comp
      (Primrec.nat_mul.comp (.const (d-1)) (Primrec.list_length.comp (words_prim.comp n)))
      (Primrec.nat_mul.comp (.const d) (Primrec.list_length.comp
        (word_mem_prim.swap.listFilter.comp (words_prim.comp n) .fst)))).primrecRel.of_eq ?_
    intro A p
    rw [words_length, width_filter]
  exact (((large_prim d).comp .fst n).or ((eq.comp .fst .snd).and (((seen_prim a).comp .snd).and
    (excl.forall_mem_list.comp (words_prim.comp n) .id)))).primrecRel

private theorem permitted_prim (a : Code) (d : ℕ) :
    PrimrecRel (fun B (p : ℕ × ℕ) => permitted a d p.1 p.2 B) := by
  have step : PrimrecRel (fun j (p : Box × ℕ × ℕ) =>
      eligible a d p.2.1 j p.2.2 (p.1.getD j [])) := by
    have h : Primrec (fun p : ℕ × Box × ℕ × ℕ => p.2.2) := Primrec.snd.comp .snd
    exact (eligible_prim a d).comp
      ((Primrec.list_getD []).comp (Primrec.fst.comp .snd) .fst)
      ((Primrec.fst.comp h).pair (Primrec.fst.pair (Primrec.snd.comp h)))
  apply (step.forall_mem_list.comp (Primrec.list_range.comp
    (Primrec.fst.comp .snd)) .id).primrecRel.of_eq
  simp [permitted]

private theorem hits_prim (a : Code) (ps : Programs) (d : ℕ) :
    PrimrecRel (fun (p : ℕ × ℕ × ℕ) i => hits a ps d p.1 p.2.1 p.2.2 i) := by
  have step : PrimrecRel (fun v (p : Box × (ℕ × ℕ × ℕ) × ℕ) =>
      inside p.1 v ∧ mark a ps p.2.2 p.2.1.1 v) := by
    have h : Primrec (fun z : Cell × Box × (ℕ × ℕ × ℕ) × ℕ => z.2.2) := Primrec.snd.comp .snd
    exact ((inside_prim.comp (Primrec.fst.comp .snd) .fst).and
      ((mark_prim a ps).comp .fst
        ((Primrec.snd.comp h).pair (Primrec.fst.comp (Primrec.fst.comp h))))).primrecRel
  have check : PrimrecRel (fun B (p : (ℕ × ℕ × ℕ) × ℕ) =>
      permitted a d p.1.2.1 p.1.2.2 B →
      ∃ v ∈ cells p.1.2.1, inside B v ∧ mark a ps p.2 p.1.1 v) := by
    have h : Primrec (fun z : Box × (ℕ × ℕ × ℕ) × ℕ => z.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp .snd)
    exact prim_imp ((permitted_prim a d).comp .fst h)
      (step.exists_mem_list.comp (cells_prim.comp (Primrec.fst.comp h)) .id)
  have cand : Primrec candidates := vectors_prim.comp (masks_prim.comp words_prim) .id
  exact (check.forall_mem_list.comp (cand.comp
    (Primrec.fst.comp (Primrec.snd.comp .fst))) .id).primrecRel

private def ready (a : Code) (ps : Programs) (d e n : ℕ) :=
  ∀ v ∈ cells n, ∃ i < d, mark a ps i e v

private theorem ready_prim (a : Code) (ps : Programs) (d : ℕ) :
    PrimrecRel (ready a ps d) := by
  have step : PrimrecRel (fun i (p : Cell × ℕ) => mark a ps i p.2 p.1) :=
    (mark_prim a ps).comp (Primrec.fst.comp .snd) (Primrec.fst.pair (Primrec.snd.comp .snd))
  have one : PrimrecRel (fun v e => ∃ i < d, mark a ps i e v) := by
    apply (step.exists_mem_list.comp (.const (List.range d)) .id).primrecRel.of_eq
    simp
  exact (one.forall_mem_list.comp (cells_prim.comp .snd) .fst).primrecRel

theorem choose_mark {a : Code} {ps : Programs} {c : ℕ → RealCode} {d : ℕ}
    (hd : 2 ≤ d) (ha : presents a c) (h : covers d c ps) :
    ∃ N : ℕ → ℕ, Computable N ∧ ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
      ∀ e t, hits a ps d e (N e) t (f e t) := by
  classical
  have ex : ∀ e, ∃ n, ready a ps d e n := cover_stage hd ha h
  let N e := Nat.find (ex e)
  have hn : Computable N := Computable.find (ready_prim a ps d).computablePred ex
  let P (p : ℕ × ℕ) i := hits a ps d p.1 (N p.1) p.2 i
  have hx : ∀ p, ∃ i, P p i :=
    fun p => hits_of_total hd (Nat.find_spec (ex p.1)) p.2
  have hc : ComputablePred (fun z : (ℕ × ℕ) × ℕ => P z.1 z.2) := by
    have pr : ComputablePred (fun z : (ℕ × ℕ × ℕ) × ℕ =>
        hits a ps d z.1.1 z.1.2.1 z.1.2.2 z.2) := (hits_prim a ps d).computablePred
    have e : Computable (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Computable.fst.comp .fst
    obtain ⟨dec, hc⟩ := pr
    exact ⟨fun z => dec ((z.1.1, N z.1.1, z.1.2), z.2),
      hc.comp ((e.pair ((hn.comp e).pair (Computable.snd.comp .fst))).pair .snd)⟩
  exact ⟨N, hn, fun e t => Nat.find (hx (e, t)), (Computable.find hc hx).to₂,
    fun e t => Nat.find_spec (hx (e, t))⟩

end Positive_Trees.Separator
