module

public import Positive_Trees.Mixture
public import Positive_Trees.Reservoir

@[expose] public section
namespace Positive_Trees.Mixture

open MeasureTheory Filter

variable {M : Mixture} {P Q : Class} {r : ℕ}

theorem many.mono (h : many P r M) (hs : P ⊆ Q) : many Q r M := by
  classical
  induction M with
  | leaf K =>
    apply (show _ ≤ r * count P K from h).trans
    exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.monotone_filter_right _
      (fun i _ h => hs h)))
  | node f ih =>
    intro n
    obtain ⟨j,hj,hf⟩ := h n
    exact ⟨j,hj,ih j hf⟩

theorem frequent.mono (h : M.frequent P) (hs : P ⊆ Q) : M.frequent Q := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.mono hs⟩

theorem many.union (h : many (P ∪ Q) r M) : many P (2*r) M ∨ many Q (2*r) M := by
  classical
  induction M with
  | @leaf B _ _ K =>
    have hc : count (P ∪ Q) K ≤ count P K + count Q K := by
      unfold count
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at *
      exact hi
    simp only [many] at h ⊢
    have hm := h.trans (Nat.mul_le_mul_left _ hc)
    rw [Nat.left_distrib] at hm
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  | node f ih =>
    simp only [many]
    by_contra! hn
    obtain ⟨⟨n,hn⟩,m,hm⟩ := hn
    obtain ⟨j,hj,hf⟩ := h (max n m)
    exact (ih j hf).elim (hn j ((le_max_left _ _).trans hj)) (hm j ((le_max_right _ _).trans hj))

theorem frequent.union (h : M.frequent (P ∪ Q)) : M.frequent P ∨ M.frequent Q := by
  obtain ⟨r,hr⟩ := h
  exact hr.union.imp (fun i => ⟨_,i⟩) (fun i => ⟨_,i⟩)

theorem All.mono (h : All P M) (hs : P ⊆ Q) : All Q M := by
  induction M with
  | leaf K => exact fun i => hs (h i)
  | node f ih => exact fun n => ih n (h n)

theorem All.frequent (h : All P M) : M.frequent P := by
  refine ⟨1,?_⟩
  induction M with
  | leaf K =>
    have hk : ∀ i, K i ∈ P := h
    simp [many, count, hk]
  | node f ih => exact fun n => ⟨n,le_rfl,ih n (h n)⟩

theorem All.infrequent (h : All P M) : ¬ M.frequent Pᶜ := by
  rintro ⟨r,hr⟩
  induction M with
  | @leaf B _ _ K =>
    have hk : ∀ i, K i ∈ P := h
    have hn : 0 < Fintype.card B := Fintype.card_pos
    simp [many, count, hk] at hr
  | node f ih =>
    obtain ⟨j,_,hj⟩ := hr 0
    exact ih j (h j) hj

private def filterOf (M : Mixture) : Filter (Set RealCode) where
  sets := {s | ¬ M.frequent sᶜ}
  univ_sets := (show All Set.univ M by
    induction M with
    | leaf K => exact fun _ => trivial
    | node f ih => exact ih).infrequent
  sets_of_superset := fun h sub h' => h (h'.mono (Set.compl_subset_compl.mpr sub))
  inter_sets := by
    intro s t hs ht h
    rw [Set.compl_inter] at h
    exact h.union.elim hs ht

private instance (M : Mixture) : (filterOf M).NeBot := by
  constructor
  intro eq
  have h : (∅ : Class) ∈ filterOf M := by rw [eq]; trivial
  have he : ¬ M.frequent (∅ : Class)ᶜ := h
  rw [Set.compl_empty] at he
  apply he
  clear he eq h
  apply All.frequent
  induction M with
  | leaf K => exact fun _ => trivial
  | node f ih => exact ih

theorem core (μ : Measure RealCode) [IsProbabilityMeasure μ] (M : Mixture)
    {B : Set RealCode} (hB : IsCompact B) {a : ℝ} (ha : 0 < a)
    (h : All {K | K ⊆ B ∧ a ≤ μ.real K} M) :
    ∃ C ⊆ B, IsCompact C ∧ a / 2 ≤ μ.real C ∧
      ∃ A : ℕ → Class, Antitone A ∧ (∀ n, M.frequent (A n)) ∧
        ∀ D ⊆ C, IsCompact D → ∃ n, ∀ K ∈ A n, a / 4 * μ.real D ≤ μ.real (K ∩ D) := by
  let U := Ultrafilter.of (filterOf M)
  have hu : ∀ᶠ K in (U : Filter (Set RealCode)), K ⊆ B ∧ a ≤ μ.real K :=
    Ultrafilter.of_le (filterOf M) h.infrequent
  have hm : ∀ᶠ K in U, a ≤ μ.real (K ∩ B) := by
    filter_upwards [hu] with K hK
    rw [Set.inter_eq_self_of_subset_left hK.1]
    exact hK.2
  obtain ⟨C,hs,hc,hC,A,hA,ha',hb⟩ := Reservoir.exists_core μ U
    (fun K => K ∩ B) hB (fun _ => Set.inter_subset_right) ha hm
  refine ⟨C,hs,hc,hC,A,hA,?_,?_⟩
  · intro n
    by_contra hn
    have ht : (A n)ᶜ ∈ filterOf M := by
      change ¬ M.frequent (A n)ᶜᶜ
      rwa [compl_compl]
    exact (Ultrafilter.compl_mem_iff_notMem.mp
      (show (A n)ᶜ ∈ U from Ultrafilter.of_le _ ht)) (ha' n)
  · intro D hd hD
    obtain ⟨n,hn⟩ := hb D hd hD
    exact ⟨n,fun K hk => (hn K hk).trans
      (measureReal_mono (fun _ h => ⟨h.1.1,h.2⟩))⟩

end Positive_Trees.Mixture
