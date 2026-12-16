module

public import Positive_Trees.RCABase

@[expose] public section

namespace Positive_Trees.RCA

open Classical

section
variable {M : Type} [Arithmetic M]

/-- Each initial segment of the set of one-bits X is a node of T. -/
def BitPath (T X : M → Prop) : Prop :=
  ∀ n, ∃ c, get c 0 = 1 ∧ T (get c n) ∧
    ∀ i < n, get c (i+1) = if X i then 2*get c i+1 else 2*get c i

/-- A single set of pairs codes paths with pairwise distinct bit sequences. -/
def BitTable (T X : M → Prop) : Prop :=
  (∀ i, BitPath T (fun n => X (pair i n))) ∧
    ∀ i j, i < j → ∃ n, ¬ (X (pair i n) ↔ X (pair j n))

end

variable {M : Type} [Model M] {T X : M → Prop} {f : M → M}

private theorem encode_step (hp : Path T f) (i : M) :
    f (i+1) = if f (i+1) = 2*f i+1 then 2*f i+1 else 2*f i := by
  split
  · assumption
  · exact (hp.2.2 i).resolve_right (by assumption)

private theorem encode_bits (hf : F f) (hp : Path T f) :
    BitPath T (fun i => f (i+1) = 2*f i+1) := by
  intro n
  obtain ⟨c,hc⟩ := tab hf (n+1)
  refine ⟨c,(hc _ (lt_succ.mpr zero_le)).trans hp.1,?_,fun i hi => ?_⟩
  · rw [hc _ (lt_succ.mpr le_rfl)]
    exact hp.2.1 n
  · rw [hc _ (lt_succ.mpr (succ_le.mpr hi)),hc _ (lt_succ.mpr hi.le)]
    split
    · assumption
    · exact (hp.2.2 i).resolve_right (by assumption)

private theorem decode_bits (hf : F f) (hp : BitPath T X) (h0 : f 0 = 1)
    (hs : ∀ i, f (i+1) = if X i then 2*f i+1 else 2*f i) : Path T f := by
  refine ⟨h0, fun n => ?_, fun i => ?_⟩
  · obtain ⟨c,hc,ht,h⟩ := hp n
    suffices get c n = f n from this ▸ ht
    refine ind (P := fun j => j ≤ n → get c j = f j) (by internal)
      (fun _ => hc.trans h0.symm) ?_ n le_rfl
    intro j ih hj
    rw [h j (succ_le.mp hj), hs j, ih (succ_le.mp hj).le]
  · rw [hs]
    split <;> simp

/-- Existence of a coded path is equivalent to existence of its set of one-bits. -/
theorem path_iff_bitPath (T : M → Prop) :
    (∃ f, F f ∧ Path T f) ↔ ∃ X, D X ∧ BitPath T X := by
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨_,?_,encode_bits hf hp⟩
    internal
  · rintro ⟨X,hx,hp⟩
    obtain ⟨u,hu,h0,hs⟩ := recF (f := fun _ : M => (1 : M))
      (g := fun _ i z => if X i then 2*z+1 else 2*z) (by internal) (by internal)
    have hf : F (u 0) := c_comp₂ hu (Model.c_const 0) Model.c_id
    exact ⟨u 0,hf,decode_bits hf hp (h0 0) (hs 0)⟩

/-- A coded table of distinct paths is equivalent to a single set of their bits. -/
theorem table_iff_bitTable (T : M → Prop) :
    (∃ g : M → M → M, F (fun z => g (p₁ z) (p₂ z)) ∧ Table T g) ↔
    ∃ X, D X ∧ BitTable T X := by
  constructor
  · rintro ⟨g,hg,hp,hd⟩
    let X (z : M) := g (p₁ z) (p₂ z+1) = 2*g (p₁ z) (p₂ z)+1
    refine ⟨X,by unfold X; internal, fun i => ?_, fun i j hij => ?_⟩
    · simpa only [X,p₁_pair,p₂_pair] using encode_bits
        (show F (g i) from c_comp₂ hg (Model.c_const i) Model.c_id) (hp i)
    · obtain ⟨n,hn⟩ := hd i j hij
      simp only [X,p₁_pair,p₂_pair]
      by_contra h
      apply hn
      refine ind (P := fun m => g i m = g j m) (by internal)
        ((hp i).1.trans (hp j).1.symm) ?_ n
      intro m ih
      have he := not_not.mp (fun e => h ⟨m,e⟩)
      exact (encode_step (hp i) m).trans ((if_congr he (by rw [ih]) (by rw [ih])).trans
        (encode_step (hp j) m).symm)
  · rintro ⟨X,hx,hp,hd⟩
    obtain ⟨g,hg,h0,hs⟩ := recF (f := fun _ : M => (1 : M))
      (g := fun i n z => if X (pair i n) then 2*z+1 else 2*z) (by internal) (by internal)
    refine ⟨g,hg,fun i => decode_bits (c_comp₂ hg (Model.c_const i) Model.c_id)
      (hp i) (h0 i) (hs i), fun i j hij => ?_⟩
    obtain ⟨n,hn⟩ := hd i j hij
    by_cases eq : g i n = g j n
    · refine ⟨n+1,?_⟩
      rw [hs,hs,eq]
      by_cases hi : X (pair i n)
      · have hj : ¬ X (pair j n) := fun h => hn (iff_of_true hi h)
        rw [ite_eq_left hi, ite_eq_right hj]
        exact (lt_succ.mpr le_rfl).ne'
      · have hj : X (pair j n) := by_contra fun h => hn (iff_of_false hi h)
        rw [ite_eq_right hi, ite_eq_left hj]
        exact (lt_succ.mpr le_rfl).ne
    · exact ⟨n,eq⟩

end Positive_Trees.RCA
