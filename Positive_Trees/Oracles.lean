module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Data.Set.Countable
public import Positive_Trees.Basic

@[expose] public section

namespace Positive_Trees

abbrev PF := ℕ → Part ℕ
abbrev Tapes := Set PF

def tape (z : RealCode) : PF := fun n => Part.some (z n).toNat

theorem tape_inj : Function.Injective tape := by
  intro a b h
  funext n
  have he := congrFun h n
  unfold tape at he
  cases ha : a n <;> cases hb : b n <;> simp_all

def computes (O : Tapes) (x : RealCode) := Nat.RecursiveIn O (tape x)

def cone (O : Tapes) : Set RealCode := {x | computes O x}

theorem cone_mono {O U : Tapes} (h : O ⊆ U) : cone O ⊆ cone U := by
  intro x hx
  exact Nat.RecursiveIn.subst hx fun f hf => .oracle f (h hf)

private def recPair (z : PF × PF) : PF :=
  fun n => Nat.pair <$> z.1 n <*> z.2 n

private def recComp (z : PF × PF) : PF :=
  fun n => z.2 n >>= z.1

private def recPrec (z : PF × PF) : PF := fun p =>
  let (a, n) := Nat.unpair p
  n.rec (z.1 a) fun y prev => do
    let i ← prev
    z.2 (Nat.pair a (Nat.pair y i))

private def recFind (f : PF) : PF := fun a =>
  Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

private def base (O : Tapes) : Tapes :=
  insert ((fun _ => 0) : PF) (insert ((fun n => Nat.succ n) : PF)
    (insert ((fun n => (Nat.unpair n).1) : PF) (insert ((fun n => (Nat.unpair n).2) : PF) O)))

private def depth (O : Tapes) : ℕ → Tapes
  | 0 => base O
  | k+1 =>
    let D := depth O k
    D ∪ recPair '' (D ×ˢ D) ∪ recComp '' (D ×ˢ D) ∪
      recPrec '' (D ×ˢ D) ∪ recFind '' D

private theorem depth_mono (O : Tapes) : Monotone (depth O) := by
  apply monotone_nat_of_le_succ
  exact fun _ _ h => .inl (.inl (.inl (.inl h)))

private theorem depth_countable {O : Tapes} (ho : O.Countable) (k : ℕ) :
    (depth O k).Countable := by
  induction k with
  | zero => exact ((((ho.insert _).insert _).insert _).insert _)
  | succ k ih =>
    have hc := ih.prod ih
    exact ((((ih.union (hc.image _)).union (hc.image _)).union (hc.image _)).union
      (ih.image _))

private theorem in_depth {O : Tapes} {f : PF} (hf : Nat.RecursiveIn O f) :
    ∃ k, f ∈ depth O k := by
  have combine : ∀ u v : PF, (∃ k, u ∈ depth O k) → (∃ k, v ∈ depth O k) →
      ∃ k, (u,v) ∈ depth O k ×ˢ depth O k := by
    rintro u v ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j, depth_mono O (le_max_left i j) hi, depth_mono O (le_max_right i j) hj⟩
  induction hf with
  | zero => exact ⟨0, .inl rfl⟩
  | succ => exact ⟨0, .inr (.inl rfl)⟩
  | left => exact ⟨0, .inr (.inr (.inl rfl))⟩
  | right => exact ⟨0, .inr (.inr (.inr (.inl rfl)))⟩
  | oracle g hg => exact ⟨0, .inr (.inr (.inr (.inr hg)))⟩
  | pair _ _ i j =>
    obtain ⟨k,h⟩ := combine _ _ i j
    exact ⟨k+1, .inl (.inl (.inl (.inr ⟨_,h,rfl⟩)))⟩
  | comp _ _ i j =>
    obtain ⟨k,h⟩ := combine _ _ i j
    exact ⟨k+1, .inl (.inl (.inr ⟨_,h,rfl⟩))⟩
  | prec _ _ i j =>
    obtain ⟨k,h⟩ := combine _ _ i j
    exact ⟨k+1, .inl (.inr ⟨_,h,rfl⟩)⟩
  | rfind _ i =>
    obtain ⟨k,h⟩ := i
    exact ⟨k+1, .inr ⟨_,h,rfl⟩⟩

theorem cone_countable {O : Tapes} (h : O.Countable) : (cone O).Countable := by
  have hc : (⋃ k, depth O k).Countable := Set.countable_iUnion (depth_countable h)
  apply (hc.preimage tape_inj).mono
  intro z hz
  exact Set.mem_iUnion.mpr (in_depth hz)

def IsIdeal (J : Set RealCode) : Prop :=
  ∀ a : Set RealCode, a.Finite → a ⊆ J → cone (tape '' a) ⊆ J

end Positive_Trees
