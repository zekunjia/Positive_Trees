module

public import Positive_Trees.RCABase

public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M] {T : M → Prop}

open Classical

private theorem split_on_path {f : M → M} (hp : Perfect T) (dt : D T)
    (df : F f) (hf : Path T f) (n : M) : ∃ i, n < i ∧ T (2*f i) ∧ T (2*f i+1) := by
  by_contra bad
  let a := n+1
  have unique (i y : M) (hi : a ≤ i) (hy : T y)
      (hc : y = 2*f i ∨ y = 2*f i+1) : y = f (i+1) := by
    have no : ¬(T (2*f i) ∧ T (2*f i+1)) :=
      fun h => bad ⟨i, succ_le.mp hi, h⟩
    have h := hf.2.1 (i+1)
    rcases hc with rfl | rfl <;> rcases hf.2.2 i with e|e <;> rw [e] at h ⊢
    · exact (no ⟨hy,h⟩).elim
    · exact (no ⟨h,hy⟩).elim
  have along : ∀ d, ∀ y < (f a+1)*E d, f a * E d ≤ y → T y → y = f (a+d) := by
    apply ind
    · internal
    · intro y hu hl _
      rw [E_zero, mul_one] at hu hl
      rw [add_zero]
      exact le_antisymm (lt_succ.mp hu) hl
    intro d ih y hu hl hy
    rw [E_succ, mul_left_comm] at hl hu
    have ha := hp.1.1 _ (hf.2.1 a)
    have hpos : 0 < f a * E d := mul_pos ha (E_pos d)
    have lo : 1 ≤ f a * E d := by simpa using succ_le.mpr hpos
    have h2 : 1 < 2*(f a * E d) := by
      apply one_lt_two.trans_le
      simpa using mul_le_mul_of_nonneg_left lo (zero_le : (0 : M) ≤ 2)
    obtain ⟨p,hp',child⟩ := child_cases (h2.trans_le hl)
    have ylo : 2*p ≤ y := by
      rcases child with rfl | rfl
      · exact le_rfl
      · exact le_self_add
    have yup : y < 2*(p+1) := by
      rw [mul_add, mul_one]
      rcases child with rfl | rfl
      · exact lt_add_of_pos_right _ (zero_lt_two)
      · exact add_lt_add_right one_lt_two _
    have pl : f a * E d ≤ p := by
      by_contra! h
      exact yup.not_ge ((mul_le_mul_of_nonneg_left
        (succ_le.mpr h) zero_le).trans hl)
    have pu : p < (f a+1)*E d := by
      by_contra! h
      exact hu.not_ge ((mul_le_mul_of_nonneg_left h zero_le).trans ylo)
    have mem : T p := by
      apply hp.1.2 p _ hp'
      rcases child with h|h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr (h ▸ hy)
    rw [ih p pu pl mem] at child
    rw [← add_assoc]
    exact unique _ _ le_self_add hy child
  obtain ⟨y, ⟨d, _, hl, hu⟩, h0, h1⟩ := hp.2.2.2 _ (hf.2.1 a)
  have hy : 0 < y := by
    by_contra! h
    have h' := hp.1.1 _ h0
    rw [le_antisymm h zero_le, mul_zero] at h'
    exact lt_irrefl _ h'
  have eq := along d y hu hl (hp.1.2 y (.inl h0) hy)
  rw [eq] at h0 h1
  exact bad ⟨a+d, succ_le.mp le_self_add, h0, h1⟩

private theorem iterate_map {s : M → M} (ds : F s) :
    ∃ u : M → M → M, F (fun z => u (p₁ z) (p₂ z)) ∧
      (∀ x, u x 0 = x) ∧ ∀ x n, u x (n+1) = s (u x n) := by
  apply recF (f := fun x => x) (g := fun _ _ y => s y) <;> internal

private theorem split_levels {f : M → M} (hp : Perfect T) (dt : D T)
    (df : F f) (hf : Path T f) : ∃ b : M → M, F b ∧ StrictMono b ∧
      ∀ i, T (2*f (b i)) ∧ T (2*f (b i)+1) := by
  obtain ⟨_,dn,hn,_⟩ := leastF (P := fun n i => n < i ∧ T (2*f i) ∧ T (2*f i+1))
    (by internal) (split_on_path hp dt df hf)
  obtain ⟨u,du,_,hs⟩ := iterate_map dn
  let b := fun i => u 0 (i+1)
  have db : F b := by unfold b; internal
  have step (i : M) : b i < b (i+1) := by
    unfold b
    rw [hs 0 (i+1)]
    exact (hn _).1
  refine ⟨b,db,?_,fun i => ?_⟩
  · intro i j hij
    have grow : ∀ n, b i < b (i+1+n) := by
      apply ind
      · internal
      · rw [add_zero]
        exact step i
      intro n ih
      rw [← add_assoc]
      exact ih.trans (step _)
    simpa only [add_tsub_cancel_of_le (succ_le.mpr hij)] using grow (j - (i+1))
  · unfold b
    rw [hs]
    exact (hn _).2

private noncomputable def firstChild (T : M → Prop) (x : M) : M :=
  if T (2*x) then 2*x else 2*x+1

private theorem firstChild_mem (pr : ∀ x, T x → T (2*x) ∨ T (2*x+1)) {x : M}
    (hx : T x) : T (firstChild T x) := by
  unfold firstChild
  split
  · assumption
  · exact (pr x hx).resolve_left (by assumption)

private noncomputable def sideRow (l : M → M → M) (b n : M) :=
  if n ≤ b then l 1 n else l (2*l 1 b+1) (n - (b+1))

private theorem sideRow_left (l : M → M → M) {n b : M} (h : n ≤ b) :
    sideRow l b n = l 1 n := ite_eq_left h

private theorem sideRow_right {l : M → M → M} (h0 : ∀ x, l x 0 = x) (b : M) :
    sideRow l b (b+1) = 2*l 1 b+1 := by
  unfold sideRow
  rw [ite_eq_right (not_le_of_gt (lt_add_of_pos_right b zero_lt_one)), tsub_self, h0]

private theorem sideRow_mem {l : M → M → M} (hl : ∀ x, T x → ∀ n, T (l x n))
    (hr : T 1) {b : M} (hb : T (2*l 1 b+1)) (n : M) : T (sideRow l b n) := by
  unfold sideRow
  split
  · exact hl 1 hr n
  · exact hl _ hb _

private theorem sideRow_step {l : M → M → M} (h0 : ∀ x, l x 0 = x)
    (hs : ∀ x i, l x (i+1) = 2*l x i ∨ l x (i+1) = 2*l x i+1) (b i : M) :
    sideRow l b (i+1) = 2*sideRow l b i ∨ sideRow l b (i+1) = 2*sideRow l b i+1 := by
  rcases lt_trichotomy i b with h|rfl|h
  · rw [sideRow_left l (succ_le.mpr h), sideRow_left l h.le]
    exact hs _ _
  · rw [sideRow_right h0, sideRow_left l le_rfl]
    exact Or.inr rfl
  · have hb := succ_le.mpr h
    have hb' := h.trans (lt_add_of_pos_right i zero_lt_one)
    unfold sideRow
    rw [ite_eq_right hb'.not_ge, ite_eq_right h.not_ge, ← tsub_add_eq_add_tsub hb]
    exact hs _ _

private theorem sideRow_ne {l : M → M → M} (h0 : ∀ x, l x 0 = x)
    (hs : ∀ x i, l x (i+1) = firstChild T (l x i)) {a b : M}
    (ha : T (2*l 1 a)) (h : a < b) : sideRow l a ≠ sideRow l b := by
  intro eq
  have he := congrFun eq (a+1)
  rw [sideRow_right h0, sideRow_left l (succ_le.mpr h),
    hs, firstChild, ite_eq_left ha] at he
  exact (lt_add_of_pos_right _ zero_lt_one).ne he.symm

/-- A perfect binary tree in the model admits a single coded table of distinct paths. -/
theorem perfect_table (dt : D T) (hp : Perfect T) :
    ∃ g : M → M → M, F (fun z => g (p₁ z) (p₂ z)) ∧ Table T g := by
  have ds : F (firstChild T) := by unfold firstChild; internal
  obtain ⟨l,dl,h0,hs⟩ := iterate_map ds
  have live (x : M) (hx : T x) : ∀ n, T (l x n) := by
    apply ind
    · internal
    · rwa [h0]
    intro n ih
    rw [hs]
    exact firstChild_mem hp.2.2.1 ih
  have step (x n : M) : l x (n+1) = 2*l x n ∨ l x (n+1) = 2*l x n+1 := by
    rw [hs, firstChild]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have dl1 : F (l 1) := by internal
  obtain ⟨b,db,mono,hb⟩ := split_levels hp dt dl1 ⟨h0 1, live 1 hp.2.1, step 1⟩
  refine ⟨fun i => sideRow l (b i),?_,fun i => ?_,fun i j h => ?_⟩
  · unfold sideRow
    internal
  · exact ⟨(sideRow_left l zero_le).trans (h0 _), sideRow_mem live hp.2.1 (hb i).2,
      sideRow_step h0 step _⟩
  · exact Function.ne_iff.mp (sideRow_ne h0 hs (hb i).1 (mono h))

end Positive_Trees.RCA
