module

public import Positive_Trees.RCASchemes

public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M] {S : Set (Set M)}
  {f : M → M} {g : M → M → M → M}

private def Trace (f : M → M) (g : M → M → M → M) (i n c : M) : Prop :=
  f i = get c 0 ∧ ∀ j < n, g i j (get c j) = get c (j+1)

private theorem exists_trace (r : ModelsRCA0 S) (hf : Graph S f)
    (hg : Graph S (fun z => g (p₁ z) (p₁ (p₂ z)) (p₂ (p₂ z)))) (i : M) :
    ∀ n, ∃ c, Trace f g i n c := by
  refine r.induction ⟨Trace f g i, ?_, fun _ => Iff.rfl⟩ ?_ ?_
  · unfold Trace
    arith_matrix
  · refine ⟨put 0 0 (f i), (get_put _ _ _).symm, fun j hj => ?_⟩
    exact (not_lt_of_ge zero_le hj).elim
  · rintro n ⟨c,h0,hs⟩
    let v := g i n (get c n)
    have stable {j : M} (h : j ≤ n) : get (put c (n+1) v) j = get c j :=
      get_put_ne _ _ _ (Order.lt_add_one_iff.mpr h).ne
    refine ⟨put c (n+1) v, h0.trans (stable zero_le).symm, fun j hj => ?_⟩
    rw [stable (Order.lt_add_one_iff.mp hj)]
    rcases (Order.lt_add_one_iff.mp hj).eq_or_lt with rfl | hl
    · exact (get_put _ _ _).symm
    · rw [stable (Order.add_one_le_iff.mpr hl)]
      exact hs j hl

private theorem trace_agree (r : ModelsRCA0 S) {i n k c d : M}
    (hc : Trace f g i n c) (hd : Trace f g i k d) (hn : n ≤ k) : get c n = get d n := by
  let P := fun j => j ≤ n → get c j = get d j
  have hp : SigmaOne S P := by
    refine ⟨fun j _ => P j, ?_, fun j => ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩⟩
    unfold P
    arith_matrix
  refine r.induction hp (fun _ => hc.1.symm.trans hd.1) ?_ n le_rfl
  intro j ih hj
  have h := Order.add_one_le_iff.mp hj
  rw [← hc.2 j h, ← hd.2 j (h.trans_le hn), ih h.le]

/-- Primitive recursion with a number parameter preserves coded graphs in RCA₀. -/
theorem ModelsRCA0.recursion (r : ModelsRCA0 S) (hf : Graph S f)
    (hg : Graph S (fun z => g (p₁ z) (p₁ (p₂ z)) (p₂ (p₂ z)))) :
    ∃ u : M → M → M, Graph S (fun z => u (p₁ z) (p₂ z)) ∧
      (∀ i, u i 0 = f i) ∧ ∀ i n, u i (n+1) = g i n (u i n) := by
  choose c hc using exists_trace r hf hg
  let u := fun i n => get (c i n) n
  have eq {i n d : M} (h : Trace f g i n d) : u i n = get d n :=
    trace_agree r (hc i n) h le_rfl
  refine ⟨u,?_,fun i => (hc i 0).1.symm,fun i n => ?_⟩
  · apply r.comprehension
    · refine ⟨fun z d => Trace f g (p₁ (p₁ z)) (p₂ (p₁ z)) d ∧
          get d (p₂ (p₁ z)) = p₂ z, ?_, fun z => ?_⟩
      · unfold Trace
        arith_matrix
      · exact ⟨fun h => ⟨_,hc _ _,h⟩,fun ⟨_,hd,he⟩ => (eq hd).trans he⟩
    · refine ⟨fun z d => Trace f g (p₁ (p₁ z)) (p₂ (p₁ z)) d ∧
          ¬ get d (p₂ (p₁ z)) = p₂ z, ?_, fun z => ?_⟩
      · unfold Trace
        arith_matrix
      · exact ⟨fun h => ⟨_,hc _ _,h⟩,fun ⟨_,hd,he⟩ h => he ((eq hd).symm.trans h)⟩
  · have lt : n < n+1 := Order.lt_add_one_iff.mpr le_rfl
    have hd := hc i (n+1)
    unfold u
    rw [trace_agree r (hc i n) hd lt.le]
    exact (hd.2 n lt).symm

end Positive_Trees.RCA
