module

public import Positive_Trees.Oracles

@[expose] public section
namespace Positive_Trees

namespace Search
open Encodable

def word (a : ℕ) : Word := (decode a).getD []
@[simp] theorem word_encode (s : Word) : word (encode s) = s := by simp [word, encodek]

theorem pr_word : Primrec word := Primrec.option_getD.comp .decode (.const [])

end Search

theorem prim_imp {α : Type} [Primcodable α] {P Q : α → Prop}
    (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred (fun a => P a → Q a) :=
  (hp.not.or hq).of_eq (fun _ => by simp [imp_iff_not_or])

def Total (O : Tapes) (f : ℕ → ℕ) := Nat.RecursiveIn O fun n => Part.some (f n)

namespace Total

variable {O : Tapes} {f g : ℕ → ℕ}

theorem prim (hf : Primrec f) : Total O f :=
  (Primrec.nat_iff.mp hf).recursiveIn

theorem comp (hf : Total O f) (hg : Total O g) :
    Total O (fun n => f (g n)) := by
  exact (Nat.RecursiveIn.comp hf hg).of_eq fun _ => by simp

theorem pair (hf : Total O f) (hg : Total O g) :
    Total O (fun n => Nat.pair (f n) (g n)) := by
  have hs (a : ℕ → ℕ) (b : ℕ) : (Part.some a <*> Part.some b) = Part.some (a b) := by
    change (pure a <*> pure b : Part ℕ) = _
    rw [pure_seq]
    rfl
  exact (Nat.RecursiveIn.pair hf hg).of_eq fun _ => by simp [hs]

theorem left : Total O (fun n => n.unpair.1) := .prim (Primrec.fst.comp Primrec.unpair)
theorem right : Total O (fun n => n.unpair.2) := .prim (Primrec.snd.comp Primrec.unpair)
theorem const (a : ℕ) : Total O (fun _ => a) := .prim (.const a)

theorem iterate (hf : Total O f) :
    Total O (fun n => f^[n.unpair.2] n.unpair.1) := by
  have h := Nat.RecursiveIn.prec (prim (O := O) (Primrec.id (α := ℕ)))
    (hf.comp (right.comp right))
  apply h.of_eq
  intro n
  dsimp only
  generalize n.unpair = p
  obtain ⟨a,k⟩ := p
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    simp at ih
    simp [ih, Function.iterate_succ_apply']

theorem least (hf : Total O f) (exists_zero : ∀ a, ∃ k, f (Nat.pair a k) = 0) :
    Total O (fun a => Nat.find (exists_zero a)) := by
  apply (Nat.RecursiveIn.rfind hf).of_eq_tot
  intro a
  apply Nat.mem_rfind.mpr
  constructor
  · simp [Nat.find_spec (exists_zero a)]
  · intro m hm
    simp [Nat.find_min (exists_zero a) hm]

end Total
end Positive_Trees
