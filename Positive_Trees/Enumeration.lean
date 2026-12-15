module

public import Positive_Trees.Small
public import Mathlib.Computability.RE

@[expose] public section

namespace Positive_Trees.Packet
open Encodable Small Nat.Partrec Nat.Partrec.Code

abbrev Family := Set RealCode → Prop

def region (a : Trace) : Set RealCode := {x | seg x a.1 ∈ a.2}

def uniform (a : Trace) : Prop := ∀ v ∈ a.2, v.length = a.1

def safe (E : Family) (S : Tree) : Prop :=
  ∀ a : Trace, uniform a → E (region a) → ∃ x, Path S x ∧ x ∈ region a

def enumerable (O : Tapes) (E : Family) : Prop :=
  ∃ f : PF, Nat.RecursiveIn O f ∧ ∀ a : Trace, uniform a →
    (E (region a) ↔ ∃ i : ℕ, 1 ∈ f (encode (a,i)))

def decodeTracePair (n : ℕ) : Trace × ℕ :=
  (Encodable.decode n).getD ((0,[]),0)

theorem decodeTracePair_prim : Primrec decodeTracePair :=
  Primrec.option_getD.comp .decode (.const ((0,[]),0))

private abbrev Witness := Trace × ℕ × ℕ

private def candidate (n : ℕ) : Witness :=
  (Encodable.decode n).getD ((0,[]),0,0)

private theorem candidate_prim : Primrec candidate :=
  Primrec.option_getD.comp .decode (.const ((0,[]),0,0))

private def certified (c : Code) (k n : ℕ) : Prop :=
  Valid k (candidate n).1 ∧
  evaln (candidate n).2.2 c (encode ((candidate n).1,(candidate n).2.1)) = some 1

private instance (c : Code) : DecidableRel (certified c) := by
  intro k n
  unfold certified
  infer_instance

private theorem check_computable (c : Code) :
    ComputablePred (fun p : ℕ × ℕ => certified c p.1 p.2) := by
  have hw := candidate_prim.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have h := PrimrecPred.and (valid_primrec.comp .fst (Primrec.fst.comp hw))
    (Primrec.eq.comp
      (primrec_evaln.comp (((Primrec.snd.comp (Primrec.snd.comp hw)).pair (.const c)).pair
        (Primrec.encode.comp
          ((Primrec.fst.comp hw).pair (Primrec.fst.comp (Primrec.snd.comp hw))))))
      (.const (some 1)))
  obtain ⟨d,hd⟩ := h
  exact ⟨d,hd.to_comp⟩

theorem trace_search {E : Family} (h : enumerable ∅ E)
    (small : ∀ k, ∃ a, Valid k a ∧ E (region a)) :
    ∃ f : ℕ → Trace, Computable f ∧ ∀ k, Valid k (f k) ∧ E (region (f k)) := by
  obtain ⟨f,hf,he⟩ := h
  have hp : Nat.Partrec f := Nat.RecursiveIn.partrec_of_oracle (fun _ h => False.elim h) hf
  obtain ⟨c,rfl⟩ := exists_code.mp hp
  have ex : ∀ k, ∃ n, certified c k n := by
    intro k
    obtain ⟨a,ha,hm⟩ := small k
    obtain ⟨i,hi⟩ := (he a ha.1).mp hm
    obtain ⟨t,ht⟩ := evaln_complete.mp hi
    refine ⟨encode (a,i,t),?_⟩
    simpa only [certified,candidate,encodek,Option.getD_some] using
      And.intro ha (show evaln t c (encode (a,i)) = some 1 from ht)
  refine ⟨fun k => (candidate (Nat.find (ex k))).1,
    (Primrec.fst.comp candidate_prim).to_comp.comp (Computable.find (check_computable c) ex),?_⟩
  intro k
  have h := Nat.find_spec (ex k)
  exact ⟨h.1,(he _ h.1.1).mpr ⟨_,evaln_complete.mpr ⟨_,h.2⟩⟩⟩

end Positive_Trees.Packet
