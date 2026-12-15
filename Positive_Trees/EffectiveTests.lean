module

public import Positive_Trees.EffectiveFlow

@[expose] public section

namespace Positive_Trees.Flow

open Encodable

theorem encode_le_endpoint (k : ℕ) (σ : Word) : encode σ ≤ endpoint k σ :=
  Nat.le_trans (Nat.left_le_pair _ _) (Nat.le_max_right _ _)

private theorem prim_imp {α : Type} [Primcodable α] {P Q : α → Prop}
    (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred (fun a => P a → Q a) :=
  (hp.not.or hq).of_eq (fun _ => by simp [imp_iff_not_or])

private def wordAt (i : ℕ) : Word := (Encodable.decode i).getD []

private theorem wordAt_prim : Primrec wordAt :=
  Primrec.option_getD.comp Primrec.decode (.const ([] : Word))

private theorem all_ready {α : Type} [Primcodable α] {k : ℕ}
    (he : Primrec (endpoint k)) {P : Word → α → Prop} {n : α → ℕ}
    (hp : PrimrecRel P) (hn : Primrec n) :
    PrimrecPred (fun a => ∀ σ, endpoint k σ ≤ n a → P σ a) := by
  have h : PrimrecRel (fun i a => endpoint k (wordAt i) ≤ n a → P (wordAt i) a) :=
    prim_imp (Primrec.nat_le.comp (he.comp (wordAt_prim.comp .fst)) (hn.comp .snd))
      (hp.comp (wordAt_prim.comp .fst) .snd)
  have h' := h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp hn))
    (Primrec.id (α := α))
  apply h'.of_eq
  intro a
  constructor
  · intro hcheck σ hs
    have hl := (encode_le_endpoint k σ).trans hs
    have hσ := hcheck (encode σ) (List.mem_range.mpr (Nat.lt_succ_of_le hl))
    simp only [wordAt, encodek, Option.getD_some, id_eq] at hσ
    exact hσ hs
  · exact fun H i _ => H (wordAt i)

private theorem tests_prim {α : Type} [Primcodable α] {k : ℕ}
    {T : α → Tree} {n : α → ℕ} {m : α → Word → ℕ}
    (he : Primrec (endpoint k)) (ht : PrimrecRel T) (hn : Primrec n) (hm : Primrec₂ m) :
    PrimrecPred (fun a => Tests (T a) k (n a) (m a)) := by
  have root : PrimrecPred (fun a => endpoint k [] ≤ n a → m a [] = 8) :=
    prim_imp (Primrec.nat_le.comp (.const _) hn)
      (Primrec.eq.comp (hm.comp .id (.const [])) (.const 8))
  have zero : PrimrecRel (fun σ a => ¬T a σ → m a σ = 0) :=
    prim_imp (ht.comp .snd .fst).not (Primrec.eq.comp (hm.comp .snd .fst) (.const 0))
  have child (b : Bool) : Primrec (fun p : Word × α => p.1 ++ [b]) :=
    Primrec.list_concat.comp .fst (.const b)
  have ready (b : Bool) :
      PrimrecPred (fun p : Word × α => endpoint k (p.1 ++ [b]) ≤ n p.2) :=
    Primrec.nat_le.comp (he.comp (child b)) (hn.comp .snd)
  have law : PrimrecRel (fun σ a => endpoint k (σ ++ [false]) ≤ n a →
      endpoint k (σ ++ [true]) ≤ n a →
      m a (σ ++ [false]) + m a (σ ++ [true]) = 4 * m a σ) :=
    prim_imp (ready false) (prim_imp (ready true)
      (Primrec.eq.comp
        (Primrec.nat_add.comp (hm.comp .snd (child false)) (hm.comp .snd (child true)))
        (Primrec.nat_mul.comp (.const 4) (hm.comp .snd .fst))))
  apply (root.and ((all_ready he zero hn).and (all_ready he law hn))).of_eq
  exact fun _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.root, h.zero, h.law⟩⟩

theorem codeTree_prim (a b k : ℕ) :
    PrimrecRel (fun w σ : Word => codeTree (fun s => w.getD (encode s) false = true)
      a b k σ) := by
  have ht : PrimrecRel (fun p : Word × Word => fun s : Word =>
      p.1.getD (encode s) false = true) :=
    Primrec.eq.comp ((Primrec.list_getD false).comp
      (Primrec.fst.comp .fst) (Primrec.encode.comp .snd)) (.const true)
  exact tests_prim (T := fun p s => p.1.getD (encode s) false = true)
    (n := fun p : Word × Word => p.2.length)
    (m := fun p : Word × Word => coefficient (readBits p.2) a b k)
    (endpoint_prim k) ht (Primrec.list_length.comp .snd)
    ((coefficient_prim a b k).comp (Primrec.snd.comp .fst) .snd)

end Positive_Trees.Flow
