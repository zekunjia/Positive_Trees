module

public import Positive_Trees.RCABase

public section

namespace Positive_Trees.RCA.Padding

variable {M : Type} [Model M]

private theorem twice_lt {x y b : M} (h : x < y) (hb : b ≤ 1) : 2*x+b < 2*y := by
  have hh : 2*x+b < 2*(x+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_right (hb.trans_lt one_lt_two) _
  exact hh.trans_le (mul_le_mul_of_nonneg_left (succ_le.mpr h) zero_le)

private theorem bit_cases {x b : M} (hx : 2*x ≤ b) (hy : b < 2*(x+1)) :
    b = 2*x ∨ b = 2*x+1 := by
  rcases hx.eq_or_lt with he|hl
  · exact Or.inl he.symm
  · have h : b < 2*x+1+1 := hy.trans_eq (by ring)
    exact Or.inr (le_antisymm (lt_succ.mp h) (succ_le.mpr hl))

private theorem bit_lt {b : M} (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  rcases hb.eq_or_lt with he|hl
  · exact Or.inr he
  · have h : b < 0+1 := by simpa using hl
    exact Or.inl (le_antisymm (lt_succ.mp h) zero_le)

private theorem branch_cases (x : M) : ∃ y b : M, b ≤ 1 ∧ x = 2*y+b := by
  have h : 2*(x/2) ≤ x := by rw [mul_comm]; exact (le_div_iff_mul_le zero_lt_two).mp le_rfl
  have h' : x < 2*(x/2+1) := by
    rw [mul_comm]
    exact (div_le_iff_lt_mul zero_lt_two).mp le_rfl
  rcases bit_cases h h' with e|e
  · exact ⟨_, 0, zero_le_one, by rw [add_zero]; exact e⟩
  · exact ⟨_, 1, le_rfl, e⟩

private theorem div_bit (x : M) {b : M} (hb : b ≤ 1) : (2*x+b)/2 = x := by
  apply le_antisymm
  · rw [div_le_iff_lt_mul zero_lt_two, mul_comm (x+1)]
    exact twice_lt (lt_succ.mpr le_rfl) hb
  · rw [le_div_iff_mul_le zero_lt_two, mul_comm]
    exact le_self_add

private theorem rem_bit (x : M) {b : M} (hb : b ≤ 1) :
    (2*x+b) - 2*((2*x+b)/2) = b := by rw [div_bit x hb, add_tsub_cancel_left]

private theorem div_shift (x n : M) {b : M} (hb : b ≤ 1) :
    (2*x+b)/E (n+1) = x/E n := by
  have lo := (le_div_iff_mul_le (a := x) (E_pos n)).mp le_rfl
  have hi := (div_le_iff_lt_mul (a := x) (E_pos n)).mp le_rfl
  apply le_antisymm
  · rw [div_le_iff_lt_mul (E_pos _), E_succ, mul_left_comm]
    exact twice_lt hi hb
  · rw [le_div_iff_mul_le (E_pos _), E_succ, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left lo zero_le).trans le_self_add

private theorem child_ht {x b : M} (hx : 0 < x) (hb : b ≤ 1) :
    ht (2*x+b) = ht x + 1 := by
  rcases bit_lt hb with rfl|rfl
  · rw [add_zero, ht_left hx]
  · rw [ht_right hx]

private theorem child_pos {x : M} (hx : 0 < x) (b : M) : 0 < 2*x+b :=
  (mul_pos zero_lt_two hx).trans_le le_self_add

private structure Projection (r : M → M) : Prop where
  coded : F r
  root : r 1 = 1
  pos : ∀ x, 0 < r x
  even : ∀ x m, 0 < x → ht x = 2*m → ∀ b ≤ 1, r (2*x+b) = r x
  odd : ∀ x m, 0 < x → ht x = 2*m+1 → ∀ b ≤ 1, r (2*x+b) = 2*r x+b

private theorem projection : ∃ r : M → M, Projection r := by
  let g (x n z : M) := z + E n * (1 + (x / E (2*n) - 2*((x / E (2*n))/2)))
  obtain ⟨q, hq, hq₀, hq₁⟩ := recF (f := fun _ : M => (1 : M)) (g := g)
    (by internal) (by unfold g; internal)
  let u (v : M) := q (p₁ v) (p₂ v)
  have hu : F u := hq
  have uz (x : M) : u (pair x 0) = 1 := by simp [u, hq₀]
  have us (x n : M) : u (pair x (n+1)) = g x n (u (pair x n)) := by simp [u, hq₁]
  have up (x n : M) : 0 < u (pair x n) := by
    apply ind (P := fun i => 0 < u (pair x i)) (by internal) _ _ n
    · rw [uz]; exact zero_lt_one
    · intro i hi
      rw [us]
      exact hi.trans_le le_self_add
  have shift (x : M) {b d : M} (hb : b ≤ 1) (hd : d ≤ 1) (n : M) :
      u (pair (2*(2*x+b)+d) (n+1)) = 2*u (pair x n)+d := by
    apply ind (P := fun j => u (pair (2*(2*x+b)+d) (j+1)) = 2*u (pair x j)+d)
      (by internal) _ _ n
    · have div_one (a : M) : a / 1 = a := by
        apply le_antisymm
        · rw [div_le_iff_lt_mul zero_lt_one, mul_one]
          exact lt_succ.mpr le_rfl
        · rw [le_div_iff_mul_le zero_lt_one, mul_one]
      rw [us, uz, uz]
      unfold g
      rw [mul_zero, E_zero, div_one, rem_bit _ hd]
      ring
    · intro j ih
      rw [us _ (j+1), ih, us x j]
      unfold g
      rw [show 2*(j+1) = 2*j+1+1 by ring, div_shift _ _ hd, div_shift _ _ hb, E_succ]
      ring
  let r (x : M) := if 2*(ht x/2) = ht x then u (pair x (ht x/2))
    else u (pair (x/2) (ht x/2))
  have ev {x m : M} (h : ht x = 2*m) : r x = u (pair x m) := by
    have hh := div_bit m (show (0 : M) ≤ 1 from zero_le_one)
    rw [add_zero] at hh
    simp [r, h, hh]
  have od {x m : M} (h : ht x = 2*m+1) : r x = u (pair (x/2) m) := by
    have ne := (lt_succ.mpr (le_refl (2*m))).ne
    simp [r, h, div_bit m (le_refl (1 : M)), ne]
  refine ⟨r, by unfold r; internal, ?_, ?_, ?_, ?_⟩
  · rw [ev (m := 0) (by simp), uz]
  · intro x
    unfold r
    split <;> exact up _ _
  · intro x m hx h b hb
    rw [od ((child_ht hx hb).trans (by rw [h])), div_bit _ hb, ev h]
  · intro x m hx h d hd
    have hc : ht (2*x+d) = 2*(m+1) := by rw [child_ht hx hd, h]; ring
    rw [ev hc, od h]
    obtain ⟨y,b,hb,rfl⟩ := branch_cases x
    rw [div_bit y hb]
    exact shift y hb hd m

private def pad (T : M → Prop) (r : M → M) (x : M) := 0 < x ∧ T (r x)

private theorem pad_tree {T : M → Prop} (hT : Tree T) {r : M → M} (hr : Projection r) :
    Tree (pad T r) := by
  refine ⟨fun _ h => h.1, fun x hc hx => ?_⟩
  have out (b : M) (hb : b ≤ 1) (h : pad T r (2*x+b)) : T (r x) := by
    have hm := h.2
    obtain ⟨m,d,hd,he⟩ := branch_cases (ht x)
    rcases bit_lt hd with rfl|rfl
    · rw [add_zero] at he
      rwa [hr.even x m hx he b hb] at hm
    · rw [hr.odd x m hx he b hb] at hm
      refine hT.2 (r x) ?_ (hr.pos x)
      rcases bit_lt hb with rfl|rfl
      · rw [add_zero] at hm
        exact Or.inl hm
      · exact Or.inr hm
  refine ⟨hx, ?_⟩
  rcases hc with h|h
  · exact out 0 zero_le_one (by rwa [add_zero])
  · exact out 1 le_rfl h

private theorem ceil_even (j : M) : ceil 1 2 (2*j) = j := by
  apply le_antisymm
  · rw [ceil_le zero_lt_two, one_mul]
  · have hh := (ceil_le (a := 1) (n := 2*j) zero_lt_two).mp le_rfl
    rw [one_mul] at hh
    exact le_of_mul_le_mul_left hh zero_lt_two

private theorem ceil_odd (j : M) : ceil 1 2 (2*j+1) = j+1 := by
  apply le_antisymm
  · rw [ceil_le zero_lt_two, one_mul, mul_add, mul_one]
    exact add_le_add_right one_le_two _
  · rw [succ_le, ← not_le, ceil_le zero_lt_two, one_mul]
    exact (lt_succ.mpr le_rfl).not_ge

private def Cheap (r : M → M) (H c m y : M) : Prop :=
  ∃ x < E (2*m+1), 0 < x ∧ ht x = 2*m ∧ 2*m ≤ H ∧ r x = y ∧ get c x < E (grid 0 H - m)

private theorem cheap_step {T : M → Prop} {r : M → M} (hr : Projection r)
    {H c m y b : M} (hy : T y) (hb : b ≤ 1) (h : Cheap r H c m y)
    (cut : ∀ x, pad T r x → ht x ≤ H →
      E (grid 0 H - ceil 1 2 (ht x)) ≤ get c x ∨
      (ht x < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x)) :
    Cheap r H c (m+1) (2*y+b) := by
  obtain ⟨x,_,hx,hd,hl,hp,hc⟩ := h
  have s := cut x ⟨hx, hp.symm ▸ hy⟩ (hd.trans_le hl)
  rw [hd, ceil_even] at s
  obtain ⟨lt,low⟩ := s.resolve_left hc.not_ge
  have bound : m + 1 ≤ grid 0 H := by
    have m_le : m ≤ 2*m := by rw [two_mul]; exact le_self_add
    have h_le : H ≤ 2*H := by rw [two_mul]; exact le_self_add
    unfold grid
    rw [zero_add]
    exact (succ_le.mpr (m_le.trans_lt lt)).trans (h_le.trans le_self_add)
  have scale : E (grid 0 H - m) = E (grid 0 H - (m+1)) + E (grid 0 H - (m+1)) := by
    rw [← two_mul, ← E_succ, tsub_add_eq_add_tsub bound, add_comm (grid 0 H) 1,
      add_comm m 1, add_tsub_add_eq_tsub_left]
  have sum := low.trans_lt hc
  rw [scale] at sum
  obtain ⟨e,he,he'⟩ : ∃ e : M, e ≤ 1 ∧ get c (2*x+e) < E (grid 0 H - (m+1)) := by
    by_cases hh : get c (2*x) < E (grid 0 H - (m+1))
    · exact ⟨0,zero_le_one,by rwa [add_zero]⟩
    · refine ⟨1,le_rfl,?_⟩
      exact lt_of_not_ge fun hbad => sum.not_ge (add_le_add (not_lt.mp hh) hbad)
  have hd' : ht (2*x+e) = 2*m+1 := by rw [child_ht hx he, hd]
  have hy' : r (2*x+e) = y := (hr.even x m hx hd e he).trans hp
  have hx' := child_pos hx e
  have s' := cut (2*x+e) ⟨hx',hy'.symm ▸ hy⟩ (hd'.trans_le (succ_le.mpr lt))
  rw [hd', ceil_odd] at s'
  obtain ⟨lt',low'⟩ := s'.resolve_left he'.not_ge
  have heq : 2*(m+1) = 2*m+1+1 := by ring
  have hd'' : ht (2*(2*x+e)+b) = 2*(m+1) := by rw [child_ht hx' hb, hd', heq]
  refine ⟨_, ((ht_iff (child_pos hx' b)).mp hd'').2, child_pos hx' b, hd'',
    heq.trans_le (succ_le.mpr lt'), ?_, ?_⟩
  · rw [hr.odd _ m hx' hd' b hb, hy']
  · rcases bit_lt hb with rfl|rfl
    · rw [add_zero]
      exact le_self_add.trans_lt (low'.trans_lt he')
    · exact le_add_self.trans_lt (low'.trans_lt he')

private theorem pad_bound {T : M → Prop} (htm : D T) (hT : Tree T) (hi : Infinite T)
    {r : M → M} (hr : Projection r) : Bound (pad T r) 1 2 0 := by
  intro H c cut
  by_contra! bad
  have rf := hr.coded
  let P (m : M) := ∀ y < E (m+1), T y → ht y = m → Cheap r H c m y
  have hP : D P := by unfold P Cheap grid; internal
  have base : P 0 := by
    intro y hy hty _
    refine ⟨1, by simp, zero_lt_one, by simp, by simp, ?_, ?_⟩
    · rw [hr.root]
      have hy' : y < 1+1 := by simpa [one_add_one_eq_two] using hy
      exact le_antisymm (by simpa [zero_add] using (succ_le.mpr (hT.1 y hty)))
        (lt_succ.mp hy')
    · simpa using bad
  have step (m : M) (ih : P m) : P (m+1) := by
    intro y _ hty hdy
    have hy : 1 < y := by
      have he := (ht_iff (hT.1 y hty)).mp hdy
      exact lt_of_lt_of_le (by simpa using E_mono (show 0 < m+1 from
        zero_le.trans_lt (lt_succ.mpr le_rfl))) he.1
    obtain ⟨z, hz, child⟩ := child_cases hy
    have hc : T z := by
      apply hT.2 z _ hz
      rcases child with e|e
      · exact Or.inl (e ▸ hty)
      · exact Or.inr (e ▸ hty)
    have hh : ht z = m := by
      rcases child with e|e
      · rw [e, ht_left hz] at hdy
        exact add_right_cancel hdy
      · rw [e, ht_right hz] at hdy
        exact add_right_cancel hdy
    have good := ih z ((ht_iff hz).mp hh).2 hc hh
    rcases child with e|e
    · have hh' := cheap_step hr hc zero_le_one good cut
      rwa [add_zero, ← e] at hh'
    · rw [e]
      exact cheap_step hr hc le_rfl good cut
  obtain ⟨y,hy,hdy⟩ := hi (H+1)
  obtain ⟨_,_,_,_,hl,_⟩ := ind hP base step (H+1) y ((ht_iff (hT.1 y hy)).mp hdy).2 hy hdy
  rw [two_mul] at hl
  exact (lt_succ.mpr (le_refl H)).not_ge (le_self_add.trans hl)

private theorem project_path {T : M → Prop} {r f : M → M} (hr : Projection r)
    (hf : F f) (hp : Path (pad T r) f) : Path T (fun i => r (f (2*i))) := by
  refine ⟨by simp [hp.1, hr.root], fun n => (hp.2.1 _).2, fun n => ?_⟩
  have heights (i : M) : ht (f i) = i := by
    refine ind (P := fun j => ht (f j) = j) (by internal) (by simp [hp.1]) ?_ i
    intro j ih
    have pos := (hp.2.1 j).1
    rcases hp.2.2 j with h|h
    · rw [h, ht_left pos, ih]
    · rw [h, ht_right pos, ih]
  have e : r (f (2*n+1)) = r (f (2*n)) := by
    have hs := hr.even _ n (hp.2.1 _).1 (heights (2*n))
    rcases hp.2.2 (2*n) with h|h
    · simpa [h] using hs 0 zero_le_one
    · rw [h]
      exact hs 1 le_rfl
  have hs := hr.odd _ n (hp.2.1 _).1 (heights (2*n+1))
  dsimp only
  rw [show 2*(n+1) = 2*n+1+1 by ring, ← e]
  rcases hp.2.2 (2*n+1) with h|h
  · left
    simpa [h] using hs 0 zero_le_one
  · right
    rw [h]
    exact hs 1 le_rfl

end Positive_Trees.RCA.Padding

namespace Positive_Trees.RCA

open Padding

/-- Padding every input bit by one free bit gives the reversal to weak König's lemma. -/
theorem one_wkl {M : Type} [Model M] (h : One M) : WKL M := by
  intro T ht hT hi
  obtain ⟨r,hr⟩ := projection (M := M)
  have rf := hr.coded
  obtain ⟨f,hf,hp⟩ := h (pad T r) (by unfold pad; internal) (pad_tree hT hr)
    ⟨1,2,0,le_rfl,one_le_two,pad_bound ht hT hi hr⟩
  exact ⟨_,Model.c_comp rf (Model.c_comp hf (Model.c_mul (Model.c_const 2) Model.c_id)),
    project_path hr hf hp⟩

end Positive_Trees.RCA
