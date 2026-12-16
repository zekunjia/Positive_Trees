module

public import Positive_Trees.RCASchemes
public import Positive_Trees.RCABase

@[expose] public section

namespace Positive_Trees.RCA.ModelsRCA0

variable {M : Type} [Arithmetic M] {S : Set (Set M)}

theorem bounded (r : ModelsRCA0 S) {P : M → Prop} (hp : Matrix S (fun z => P (p₁ z))) :
    {x | P x} ∈ S :=
  r.comprehension ⟨fun x _ => P x, hp, fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩
    ⟨fun x _ => ¬ P x, hp.neg, fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩

theorem induct (r : ModelsRCA0 S) {P : M → Prop} (hp : Matrix S (fun z => P (p₁ z)))
    (h0 : P 0) (hs : ∀ i, P i → P (i+1)) : ∀ i, P i :=
  r.induction ⟨fun x _ => P x, hp, fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩ h0 hs

theorem substitute (r : ModelsRCA0 S) (v : M → M) (P : M → M → Prop)
    (hv : Matrix S (fun z => v (p₁ z) = p₂ z))
    (hp : Matrix S (fun z => P (p₁ z) (p₂ z))) : {x | P x (v x)} ∈ S := by
  apply r.comprehension
  · exact ⟨fun x y => v x = y ∧ P x y, hv.and hp, fun x => by simp⟩
  · exact ⟨fun x y => v x = y ∧ ¬ P x y, hv.and hp.neg, fun x => by simp⟩

theorem unary (r : ModelsRCA0 S) {f : M → M} (hf : Graph S f) (t : M → M)
    (ht : Term (fun z => t (p₂ z))) : Graph S (fun x => t (f x)) :=
  r.substitute (fun z => f (p₁ z)) (fun z v => t v = p₂ z)
    (by arith_matrix) (Matrix.eq ht (by arith_matrix))

private theorem pair_eq (a b c : M) : pair a b = c ↔ a = p₁ c ∧ b = p₂ c := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl,rfl⟩; simp

theorem binary (r : ModelsRCA0 S) {f g : M → M} (hf : Graph S f) (hg : Graph S g)
    (t : M → M → M) (ht : Term (fun z => t (p₁ (p₂ z)) (p₂ (p₂ z)))) :
    Graph S (fun x => t (f x) (g x)) := by
  have h := r.substitute (fun z => pair (f (p₁ z)) (g (p₁ z)))
    (fun z v => t (p₁ v) (p₂ v) = p₂ z) (by simp_rw [pair_eq]; arith_matrix)
    (Matrix.eq ht (by arith_matrix))
  simpa only [Graph,p₁_pair,p₂_pair] using h

theorem ternary (r : ModelsRCA0 S) {f g h : M → M}
    (hf : Graph S f) (hg : Graph S g) (hh : Graph S h) (t : M → M → M → M)
    (ht : Term (fun z => t (p₁ (p₂ z)) (p₁ (p₂ (p₂ z))) (p₂ (p₂ (p₂ z))))) :
    Graph S (fun x => t (f x) (g x) (h x)) := by
  have eq := r.binary hf (r.binary hg hh pair (by arith_matrix))
    (fun a z => t a (p₁ z) (p₂ z)) ht
  simpa only [p₁_pair,p₂_pair] using eq

theorem compare (r : ModelsRCA0 S) {f g : M → M} (hf : Graph S f) (hg : Graph S g)
    (P : M → M → Prop) (hp : Matrix S (fun z => P (p₁ (p₂ z)) (p₂ (p₂ z)))) :
    {x | P (f x) (g x)} ∈ S := by
  have h := r.substitute (fun z => pair (f z) (g z)) (fun _ v => P (p₁ v) (p₂ v))
    (by simp_rw [pair_eq]; arith_matrix) hp
  simpa only [p₁_pair,p₂_pair] using h

theorem least (r : ModelsRCA0 S) {P : M → M → Prop}
    (hp : {z | P (p₁ z) (p₂ z)} ∈ S) (he : ∀ i, ∃ j, P i j) :
    ∃ f : M → M, Graph S f ∧ (∀ i, P i (f i)) ∧ ∀ i j, P i j → f i ≤ j := by
  have ex (i : M) : ∃ j, P i j ∧ ∀ k < j, ¬ P i k := by
    by_contra hn
    have all : ∀ n, ∀ j < n, ¬ P i j := by
      refine r.induct (P := fun n => ∀ j < n, ¬ P i j) ?_ ?_ ?_
      · arith_matrix
      · simp
      intro n ih j hj
      rcases (lt_succ.mp hj).eq_or_lt with rfl|h
      · exact fun hj => hn ⟨_,hj,ih⟩
      exact ih j h
    obtain ⟨j,hj⟩ := he i
    exact all (j+1) j (lt_succ.mpr le_rfl) hj
  choose f hf hm using ex
  have le (i j) (h : P i j) : f i ≤ j := le_of_not_gt fun h' => hm i j h' h
  refine ⟨f,?_,hf,le⟩
  have eq (i j) : f i = j ↔ P i j ∧ ∀ k < j, ¬ P i k := by
    constructor
    · rintro rfl
      exact ⟨hf i,hm i⟩
    · exact fun ⟨h,l⟩ => le_antisymm (le i j h) (le_of_not_gt fun h' => l _ h' (hf i))
  unfold Graph
  simp_rw [eq]
  apply r.bounded
  arith_matrix

end Positive_Trees.RCA.ModelsRCA0
