module

public import Positive_Trees.Mixture
public import Positive_Trees.Packet

/-! At each positive depth, `fails` fixes a bound on the number of cylinders to delete
and allows arbitrarily large deletion levels. The cylinders themselves can be chosen later. -/

@[expose] public section
namespace Positive_Trees.Packet

open Hit Mixture

def after (F : Family) (s L : ℕ) : Family :=
  fun H => ∃ A : Finset (Hit.Group L), A.card ≤ s ∧ F (remove H A)

def fails : ℕ → Family → Set RealCode → Prop
  | 0,F,H => F H
  | d+1,F,H => ∃ s, ∀ N, ∃ L ≥ N, fails d (after F s L) H

variable {d : ℕ} {F G : Family} {H : Set RealCode}

theorem fails.mono (h : fails d F H) (f : ∀ U, F U → G U) : fails d G H := by
  induction d generalizing F G with
  | zero => exact f _ h
  | succ d ih =>
    obtain ⟨s,hs⟩ := h
    refine ⟨s,fun n => ?_⟩
    obtain ⟨l,hl,hf⟩ := hs n
    refine ⟨l,hl,ih hf ?_⟩
    rintro U ⟨A,ha,hA⟩
    exact ⟨A,ha,f _ hA⟩

private theorem commute {m n : ℕ} (H : Set RealCode)
    (A : Finset (Hit.Group m)) (B : Finset (Hit.Group n)) :
    remove (remove H A) B = remove (remove H B) A := by
  ext x
  simp only [remove, Set.mem_ofPred_eq]
  tauto

theorem fails.move {n : ℕ} (A : Finset (Hit.Group n)) :
    fails d F (remove H A) ↔ fails d (fun U => F (remove U A)) H := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    simp only [fails, ih]
    have eq (s L : ℕ) : (fun U => after F s L (remove U A)) =
        after (fun U => F (remove U A)) s L := by
      funext U
      unfold after
      exact propext (exists_congr fun B => by rw [commute])
    simp_rw [eq]

theorem fails.or (h : fails d (fun U => F U ∨ G U) H) :
    fails d F H ∨ fails d G H := by
  induction d generalizing F G with
  | zero => exact h
  | succ d ih =>
    obtain ⟨s,hs⟩ := h
    by_contra! neg
    obtain ⟨n,hn⟩ := not_forall.mp (fun h => neg.1 ⟨s,h⟩)
    obtain ⟨m,hm⟩ := not_forall.mp (fun h => neg.2 ⟨s,h⟩)
    obtain ⟨l,hl,hf⟩ := hs (max n m)
    have hd : fails d (fun U => after F s l U ∨ after G s l U) H := by
      apply hf.mono
      rintro U ⟨A,ha,hA|hA⟩
      · exact Or.inl ⟨A,ha,hA⟩
      · exact Or.inr ⟨A,ha,hA⟩
    exact (ih hd).elim (fun he => hn ⟨l,(le_max_left _ _).trans hl,he⟩)
      (fun he => hm ⟨l,(le_max_right _ _).trans hl,he⟩)

theorem fails.some (h : fails d F H) : ∃ U, F U := by
  induction d generalizing F with
  | zero => exact ⟨H,h⟩
  | succ d ih =>
    obtain ⟨_,hs⟩ := h
    obtain ⟨_,_,hL⟩ := hs 0
    obtain ⟨_,_,_,hU⟩ := ih hL
    exact ⟨_,hU⟩

private theorem fixColor {I : Type} (s : Finset I) (V : I → Family)
    (h : fails d (fun U => ∃ i ∈ s, V i U) H) : ∃ i ∈ s, fails d (V i) H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨_,i,hi,_⟩ := h.some
    exact (Finset.notMem_empty i hi).elim
  | @insert i s _ ih =>
    have hm : fails d (fun U => V i U ∨ ∃ j ∈ s, V j U) H := by
      apply h.mono
      rintro U ⟨j,hj,hv⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hv
      exact Or.inr ⟨_,hj,hv⟩
    rcases hm.or with hi|hr
    · exact ⟨i,Finset.mem_insert_self _ _,hi⟩
    obtain ⟨j,hj,hf⟩ := ih hr
    exact ⟨j,Finset.mem_insert_of_mem hj,hf⟩

theorem fails.fix {s L : ℕ} (h : fails d (after F s L) H) :
    ∃ A : Finset (Hit.Group L), A.card ≤ s ∧ fails d F (remove H A) := by
  classical
  let D := (Finset.univ : Finset (Finset (Hit.Group L))).filter (fun A => A.card ≤ s)
  have hf : fails d (fun U => ∃ A ∈ D, F (remove U A)) H := by
    apply h.mono
    exact fun _ ⟨A,ha,hf⟩ => ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,hf⟩
  obtain ⟨A,ha,hA⟩ := fixColor D (fun A U => F (remove U A)) hf
  exact ⟨A,(Finset.mem_filter.mp ha).2,(fails.move A).mpr hA⟩

/-- A failed iterated test admits common deletion lengths at each node,
even when the actual deletions are selected at the leaves. -/
theorem fails.of_test {E : Family} {t p q n : ℕ} (h : ¬test E H t p q n d) :
    fails d (fun U => ¬test E U t p q n 0) H := by
  induction d generalizing H with
  | zero => exact h
  | succ d ih =>
    rw [test] at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    refine ⟨s,fun N => ?_⟩
    obtain ⟨L,hL,A,hA,hf⟩ := hs N
    exact ⟨L,hL,((fails.move A).mp (ih hf)).mono (fun _ he => ⟨A,hA,he⟩)⟩

theorem fails.mix (h : fails d F H) (Q : Class) (V : Class → ℕ → Family)
    (hf : ∀ U, F U → ∃ M : Mixture, All Q M ∧ ∀ P r, many P r M → V P r U) :
    ∃ M : Mixture, All Q M ∧ ∀ P r, many P r M → fails d (V P r) H := by
  induction d generalizing F V with
  | zero =>
    obtain ⟨M,ha,hb⟩ := hf H h
    exact ⟨M,ha,fun P r hp => hb P r hp⟩
  | succ d ih =>
    obtain ⟨s,hs⟩ := h
    choose L hl ht using hs
    have step (j : ℕ) : ∃ M : Mixture, All Q M ∧ ∀ P r, many P r M →
        fails d (after (V P r) s (L j)) H := by
      apply ih (ht j) (fun P r => after (V P r) s (L j))
      rintro U ⟨A,ha,hU⟩
      obtain ⟨M,hm,hg⟩ := hf _ hU
      exact ⟨M,hm,fun P r hP => ⟨A,ha,hg P r hP⟩⟩
    choose M hm hg using step
    refine ⟨.node M,hm,fun P r hP => ⟨s,fun N => ?_⟩⟩
    obtain ⟨j,hj,hpj⟩ := hP N
    exact ⟨L j,hj.trans (hl j),hg j P r hpj⟩

end Positive_Trees.Packet
