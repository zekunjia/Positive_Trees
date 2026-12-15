module

public import Positive_Trees.DensityBridge
public import Positive_Trees.Flow
public import Positive_Trees.Paths

@[expose] public section

namespace Positive_Trees.Translations

open List

def shift (T : Tree) (v : Word) : Tree := fun s => T (v ++ s)

def meet (W : Tree) (C : ℕ → Tree) (v : ℕ → Word) (m : ℕ) : Tree :=
  fun s => W s ∧ ∀ k < m, shift (C k) (v k) s

def diagonal (W : Tree) (C : ℕ → Tree) (v : ℕ → Word) : Tree :=
  fun s => meet W C v s.length s

variable {W : Tree} {C : ℕ → Tree} {v : ℕ → Word}

theorem diagonal_closed (hw : Closed W) (hc : ∀ k, Closed (C k)) :
    Closed (diagonal W C v) := by
  intro s t p ht
  refine ⟨hw p ht.1, fun k hk => ?_⟩
  apply hc k _ (ht.2 k (hk.trans_le p.length_le))
  obtain ⟨u, rfl⟩ := p
  exact ⟨u, List.append_assoc _ _ _⟩

private theorem width_union {A B E : Tree} (h : ∀ s, A s → B s → E s) (n : ℕ) :
    width A n + width B n ≤ 2 ^ n + width E n := by
  let F : Tree := fun _ => True
  have full : width F n = 2 ^ n := by
    classical
    simp [F, width]
  have sub : levelWords A n ∪ levelWords B n ⊆ levelWords F n := by
    intro s hs
    refine mem_levelWords.mpr ⟨trivial, ?_⟩
    rcases Finset.mem_union.mp hs with ha | hb
    · exact (mem_levelWords.mp ha).2
    · exact (mem_levelWords.mp hb).2
  have sub' : levelWords A n ∩ levelWords B n ⊆ levelWords E n := by
    intro s hs
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hs
    obtain ⟨hm, hl⟩ := mem_levelWords.mp ha
    exact mem_levelWords.mpr ⟨h s hm (mem_levelWords.mp hb).1, hl⟩
  have bound := Nat.add_le_add (Finset.card_le_card sub) (Finset.card_le_card sub')
  simpa only [Finset.card_union_add_card_inter, card_levelWords, full] using bound

private theorem budget {b : ℕ} (hw : ∀ n, 2 ^ n ≤ 2 ^ b * width W n)
    (good : ∀ k n, 2 ^ (b + 1 + (k + 1)) * 2 ^ n ≤
      2 ^ (b + 1 + (k + 1)) * width (shift (C k) (v k)) n + 2 ^ n)
    (n m : ℕ) :
    2 ^ m * 2 ^ n + 2 ^ n ≤ 2 ^ (b + 1 + m) * width (meet W C v m) n := by
  induction m with
  | zero =>
    have h0 : meet W C v 0 = W := by funext s; simp [meet]
    rw [h0, Nat.add_zero, Nat.pow_succ, Nat.mul_right_comm]
    have := hw n
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  | succ m ih =>
    have sub (s : Word) (h : meet W C v m s) (ht : shift (C m) (v m) s) :
        meet W C v (m+1) s := by
      refine ⟨h.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h.2 i hi
      · exact ht
    have step := Nat.mul_le_mul_left (2 ^ (b + 1 + (m + 1))) (width_union sub n)
    have hg := good m n
    rw [Nat.mul_add, Nat.mul_add] at step
    have twice : ∀ w, 2 ^ (b + 1 + (m + 1)) * w = 2 ^ (b + 1 + m) * w * 2 := by
      intro w
      rw [← Nat.add_assoc, Nat.pow_succ _ (b + 1 + m), Nat.mul_right_comm]
    rw [twice (width (meet W C v m) n)] at step
    rw [Nat.pow_succ _ m, Nat.mul_right_comm (2 ^ m) 2]
    omega

private theorem dense_shift {T : Tree} (ht : Closed T) (hp : Positive T) (q : ℕ)
    (hq : 1 < q) : ∃ w, ∀ n, q * 2 ^ n ≤ q * width (shift T w) n + 2 ^ n := by
  classical
  let test : Density.Test := fun s => decide (T s)
  have same : (fun s => test s = true) = T := by funext s; simp [test]
  have tree : Density.IsTree test := (Density.isTree_iff _).mpr (same.symm ▸ ht)
  have pos : Density.Positive test := (Density.positive_iff _).mpr (same.symm ▸ hp)
  obtain ⟨w, hw⟩ := Density.individual tree pos (by decide : 0 < 1) hq
  refine ⟨w, fun n => ?_⟩
  unfold shift
  simpa only [Density.count_eq_width, test, decide_eq_true_eq, Nat.one_mul] using hw n

theorem retain {b : ℕ} (hw : ∀ n, 2 ^ n ≤ 2 ^ b * width W n)
    (hc : ∀ k, Closed (C k)) (hp : ∀ k, Positive (C k)) :
    ∃ v, ∀ n, 2 ^ n ≤ 2 ^ (b + 1) * width (diagonal W C v) n := by
  have d (k : ℕ) := dense_shift (hc k) (hp k) (2 ^ (b + 1 + (k + 1)))
    (Nat.one_lt_two_pow (by omega))
  let v := fun k => Classical.choose (d k)
  refine ⟨v, fun n => ?_⟩
  have eq : levelWords (diagonal W C v) n = levelWords (meet W C v n) n := by
    ext s
    simp only [mem_levelWords, diagonal]
    by_cases hs : s.length = n <;> simp [hs]
  have aux := budget (v := v) (C := C) hw (fun k => Classical.choose_spec (d k)) n n
  rw [Nat.pow_add _ (b + 1), Nat.mul_comm (2 ^ (b+1)) (2 ^ n), Nat.mul_assoc] at aux
  rw [← card_levelWords, eq, card_levelWords]
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans aux) (Nat.two_pow_pos n)

def prepend (w : Word) (x : RealCode) : RealCode := fun i =>
  if hi : i < w.length then w[i] else x (i - w.length)

theorem prepend_injective (w : Word) : Function.Injective (prepend w) := by
  intro x y eq
  funext i
  have := congrFun eq (i + w.length)
  simpa [prepend, show ¬ i + w.length < w.length by omega] using this

theorem seg_prepend (w : Word) (x : RealCode) (n : ℕ) :
    seg (prepend w x) (w.length + n) = w ++ seg x n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    by_cases hi : i < w.length
    · rw [List.getElem_append_left hi]
      simp [seg, prepend, hi]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
      simp [seg, prepend, hi]

theorem path_iff (hc : ∀ k, Closed (C k)) (x : RealCode) :
    Path (diagonal W C v) x ↔ Path W x ∧ ∀ k, Path (C k) (prepend (v k) x) := by
  constructor
  · intro h
    refine ⟨fun n => (h n).1, ?_⟩
    intro k n
    have hlong : C k (seg (prepend (v k) x) ((v k).length + (n + k + 1))) := by
      rw [seg_prepend]
      exact (h (n+k+1)).2 k (by rw [seg_length]; omega)
    exact hc k (seg_mono _ (by omega)) hlong
  · rintro ⟨hw, hf⟩ n
    refine ⟨hw n, fun k _ => ?_⟩
    have hlong := hf k ((v k).length + n)
    rw [seg_prepend] at hlong
    exact hlong

def translate (w : Word) (g : RealCode) : RealCode := fun z =>
  prepend w (row g z.unpair.1) z.unpair.2

theorem row_translate (w : Word) (g : RealCode) (i : ℕ) :
    row (translate w g) i = prepend w (row g i) := by
  funext r
  simp only [row, translate, Nat.unpair_pair]

theorem translate_solution (hc : ∀ k, Closed (C k)) {g : RealCode}
    (hg : ArraySolution (diagonal W C v) g) :
    ArraySolution W g ∧ ∀ k, ArraySolution (C k) (translate (v k) g) := by
  have rows (i : ℕ) := (path_iff hc _).mp (hg.1 i)
  refine ⟨⟨fun i => (rows i).1, hg.2⟩, fun k => ⟨?_, ?_⟩⟩
  · intro i
    rw [row_translate]
    exact (rows i).2 k
  · intro i j eq
    rw [row_translate, row_translate] at eq
    exact hg.2 (prepend_injective _ eq)

/-- For countably many positive trees one can choose one prefix per tree and a positive
subtree of `W` so that prepending each prefix maps all its paths into the corresponding tree. -/
theorem simultaneous (hw : Closed W) (hp : Positive W)
    (hc : ∀ k, Closed (C k)) (hpos : ∀ k, Positive (C k)) :
    ∃ v, Closed (diagonal W C v) ∧ Positive (diagonal W C v) ∧
      (∀ x, Path (diagonal W C v) x ↔ Path W x ∧ ∀ k, Path (C k) (prepend (v k) x)) ∧
      ∀ g, ArraySolution (diagonal W C v) g →
        ArraySolution W g ∧ ∀ k, ArraySolution (C k) (translate (v k) g) := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨v', hv⟩ := retain hb hc hpos
  exact ⟨v', diagonal_closed hw hc, ⟨b+1, hv⟩, path_iff hc, fun _ => translate_solution hc⟩

theorem with_preservation (P : RealCode → Prop)
    (step : ∀ S, Closed S → Positive S → ∃ g, ArraySolution S g ∧ P g)
    (hw : Closed W) (hp : Positive W) (hc : ∀ k, Closed (C k)) (hpos : ∀ k, Positive (C k)) :
    ∃ g, ArraySolution W g ∧ P g ∧ ∀ k, ∃ w, ArraySolution (C k) (translate w g) := by
  obtain ⟨u, hclosed, hpositive, _, transfer⟩ := simultaneous hw hp hc hpos
  obtain ⟨g, hg, hP⟩ := step _ hclosed hpositive
  obtain ⟨main, requests⟩ := transfer g hg
  exact ⟨g, main, hP, fun k => ⟨u k, requests k⟩⟩

theorem exists_arrays (hw : Closed W) (hp : Positive W) (hc : ∀ k, Closed (C k))
    (hpos : ∀ k, Positive (C k)) :
    ∃ g, ArraySolution W g ∧ ∀ k, ∃ w, ArraySolution (C k) (translate w g) := by
  obtain ⟨u, hclosed, hpositive, _, transfer⟩ := simultaneous hw hp hc hpos
  obtain ⟨b, hb⟩ := (positive_iff_bound _).mp hpositive
  obtain ⟨R, hr, cl, sub, split, _⟩ := Flow.positive_perfect
    (T := diagonal W C u) (fun p => hclosed p) le_rfl le_rfl hb
  have hs := pathTable_solution (T := R) ⟨hr, (fun {_ _} p => cl p), split⟩
  obtain ⟨main, requests⟩ := transfer (pathTable R) ⟨fun i n => sub _ (hs.1 i n), hs.2⟩
  exact ⟨_, main, fun k => ⟨u k, requests k⟩⟩

end Positive_Trees.Translations
