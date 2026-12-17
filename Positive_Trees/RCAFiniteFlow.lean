module

public import Positive_Trees.RCASlackScale
import Mathlib.Tactic.NormNum

public section

namespace Positive_Trees.RCA

variable {M : Type} [Model M]

private theorem scan (B : M) (idx : M → M) (f : M → M → M)
    (hi : F idx) (hinj : ∀ i j, i < j → j ≤ B → idx i ≠ idx j)
    (hf : ∀ g h : M → M, F g → F h → F (fun t => f (g t) (h t))) :
    ∃ c, ∀ i ≤ B, ∃ z, get c (idx i) = f (idx i) z ∧
      ∀ j < i, get z (idx j) = get c (idx j) := by
  obtain ⟨u,hu,_,hs⟩ := recF (f := fun _ : M => (0 : M))
    (g := fun _ i c => put c (idx i) (f (idx i) c)) (by internal) (by
      have step := hf (fun z => idx (p₁ (p₂ z))) (fun z => p₂ (p₂ z))
        (by internal) (by internal)
      internal)
  have hU : F (fun i => u 0 i) := by internal
  have stable (i : M) (d : M) : i < d → d ≤ B + 1 →
      get (u 0 d) (idx i) = f (idx i) (u 0 i) := by
    refine ind (P := fun n => i < n → n ≤ B + 1 →
      get (u 0 n) (idx i) = f (idx i) (u 0 i)) (by internal) ?_ ?_ d
    · intro h
      exact (not_lt_of_ge zero_le h).elim
    · intro n ih h hB
      rw [hs]
      rcases (lt_succ.mp h).eq_or_lt with rfl | hlt
      · exact get_put _ _ _
      · rw [get_put_ne _ _ _ (hinj i n hlt (le_of_add_le_add_right hB))]
        exact ih hlt (le_trans le_self_add hB)
  refine ⟨u 0 (B+1), fun i hiB => ⟨u 0 i, stable i _ (lt_succ.mpr hiB) le_rfl, ?_⟩⟩
  intro j hj
  exact (stable j i hj (hiB.trans le_self_add)).trans
    (stable j _ (lt_succ.mpr (hj.le.trans hiB)) le_rfl).symm

private theorem ascend (B : M) (f : M → M → M)
    (hf : ∀ g h : M → M, F g → F h → F (fun t => f (g t) (h t))) :
    ∃ c, ∀ x ≤ B, ∃ z, get c x = f x z ∧ ∀ y < x, get z y = get c y :=
  scan B (fun x => x) f (by internal) (fun _ _ h _ => h.ne) hf

private theorem descend (B : M) (f : M → M → M)
    (hf : ∀ g h : M → M, F g → F h → F (fun t => f (g t) (h t))) :
    ∃ c, ∀ x ≤ B, ∃ z, get c x = f x z ∧
      ∀ y, x < y → y ≤ B → get z y = get c y := by
  obtain ⟨c,hc⟩ := scan B (fun x => B-x) f (by internal)
    (fun _ _ h hj => ((tsub_lt_tsub_iff_left_of_le hj).mpr h).ne') hf
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨z,hz,hprev⟩ := hc (B-x) tsub_le_self
  rw [tsub_tsub_cancel_of_le hx] at hz
  refine ⟨z,hz,fun y hy hyB => ?_⟩
  have h := hprev (B-y) ((tsub_lt_tsub_iff_left_of_le hyB).mpr hy)
  rwa [tsub_tsub_cancel_of_le hyB] at h

private theorem node_bound {x H : M} (hx : 0 < x) (hn : ht x ≤ H) : x ≤ E (H+1) :=
  ((ht_iff hx).mp rfl).2.le.trans (E_mono.monotone (add_le_add_left hn 1))

private theorem before_left {x : M} (hx : 0 < x) : x < 2*x := by
  rw [two_mul]
  exact lt_add_of_pos_right _ hx

private theorem left_pos {x : M} (hx : 0 < x) : 0 < 2*x := hx.trans (before_left hx)

private theorem before_right {x : M} (hx : 0 < x) : x < 2*x+1 :=
  (before_left hx).trans_le le_self_add

private theorem right_pos {x : M} (hx : 0 < x) : 0 < 2*x+1 := hx.trans (before_right hx)

private theorem left_bound {x H : M} (hx : 0 < x) (hn : ht x < H) : 2*x ≤ E (H+1) :=
  node_bound (left_pos hx) (by rw [ht_left hx]; exact succ_le.mpr hn)

private theorem right_bound {x H : M} (hx : 0 < x) (hn : ht x < H) : 2*x+1 ≤ E (H+1) :=
  node_bound (right_pos hx) (by rw [ht_right hx]; exact succ_le.mpr hn)

variable {T : M → Prop} {a b k p H : M}

private def rounded (T : M → Prop) [DecidablePred T] (a b k H x c : M) : M :=
  if T x then
    if ht x < H then min (cap a b k (ht x)) ((get c (2*x) + get c (2*x+1)) / 4)
    else cap a b k (ht x)
  else 0

private theorem rounding (dt : D T) [DecidablePred T] (a b k H : M) :
    ∃ c : M, ∀ x, 0 < x → ht x ≤ H → get c x = rounded T a b k H x c := by
  obtain ⟨c,hc⟩ := descend (E (H+1)) (rounded T a b k H) (by
    intro g h hg hh
    unfold rounded cap grid
    internal)
  refine ⟨c, fun x hx hn => ?_⟩
  obtain ⟨z,hz,hprev⟩ := hc x (node_bound hx hn)
  rw [hz]
  unfold rounded
  by_cases h : ht x < H
  · rw [hprev _ (before_left hx) (left_bound hx h),
      hprev _ (before_right hx) (right_bound hx h)]
  · simp only [ite_eq_right h]

private def factor (H n : M) := E (2 * (H - n))

private theorem E_two : E (2 : M) = 4 := by
  rw [← one_add_one_eq_two, E_succ, E_one]
  norm_num

private theorem factor_step {n : M} (hn : n < H) :
    factor H n = 4 * factor H (n+1) := by
  have hs : H - n = (H - (n+1)) + 1 := by
    apply tsub_eq_of_eq_add
    rw [add_assoc, add_comm 1 n, tsub_add_cancel_of_le (succ_le.mpr hn)]
  unfold factor
  rw [hs, mul_add, mul_one, E_add, E_two, mul_comm]

private theorem scale_cap {n : M} (ha : 1 ≤ a) (hab : a ≤ b) (hn : n ≤ H) :
    E (grid k H - ceil a b n) = cap a b k n * factor H n := by
  have hceil : ceil a b n ≤ grid k n := by
    apply (ceil_le (zero_lt_one.trans_le (ha.trans hab))).mpr
    apply (mul_le_mul_of_nonneg_right hab zero_le).trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    unfold grid
    rw [two_mul]
    exact le_trans (le_trans le_self_add le_add_self) le_self_add
  have hgrid : grid k n + 2*(H-n) = grid k H := by
    calc
      _ = k + 2 * (H-n+n) + 2 := by unfold grid; ring
      _ = _ := by rw [tsub_add_cancel_of_le hn]; rfl
  unfold cap factor
  rw [← E_add, tsub_add_eq_add_tsub hceil, hgrid]

private theorem merge_cost {l r q p : M} (h : l + r ≤ 4 * (q + 1)) :
    (l + 2) * p + (r + 2) * p ≤ (q + 2) * (4 * p) := by
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  calc
    l + 2 + (r + 2) = l + r + 4 := by ring
    _ ≤ 4 * (q + 1) + 4 := add_le_add_left h _
    _ = (q + 2) * 4 := by ring

private theorem assign {p l r : M} (h : 4 * p ≤ l + r) :
    min l (4 * p) ≤ l ∧ 4 * p - min l (4 * p) ≤ r := by
  refine ⟨min_le_left _ _, tsub_le_iff_left.mpr ?_⟩
  rcases le_total l (4 * p) with hle | hle
  · rwa [min_eq_left hle]
  · rw [min_eq_right hle]
    exact le_self_add

private theorem rounded_properties [DecidablePred T] {c : M}
    (hc : ∀ x, 0 < x → ht x ≤ H → get c x = rounded T a b k H x c) :
    (∀ x, 0 < x → ht x ≤ H → (¬T x → get c x = 0) ∧ get c x ≤ cap a b k (ht x)) ∧
    ∀ x, 0 < x → ht x < H → 4 * get c x ≤ get c (2*x) + get c (2*x+1) := by
  constructor
  · intro x hx hn
    rw [hc x hx hn]
    unfold rounded
    by_cases ht : T x
    · rw [ite_eq_left ht]
      refine ⟨fun h => (h ht).elim, ?_⟩
      split
      · exact min_le_left _ _
      · exact le_rfl
    · rw [ite_eq_right ht]
      exact ⟨fun _ => rfl, zero_le⟩
  · intro x hx hn
    rw [hc x hx hn.le]
    unfold rounded
    by_cases ht : T x
    · rw [ite_eq_left ht, ite_eq_left hn, mul_comm]
      exact (le_div_iff_mul_le (by norm_num : (0 : M) < 4)).mp (min_le_right _ _)
    · rw [ite_eq_right ht, mul_zero]
      exact zero_le

private theorem root_bound [DecidablePred T] (tr : Tree T)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) {c : M}
    (hc : ∀ x, 0 < x → ht x ≤ H → get c x = rounded T a b (k+p) H x c) : units p ≤ get c 1 := by
  let score (x : M) := (get c x + 2) * factor H (ht x)
  obtain ⟨d,hd⟩ := tab (f := score) (by unfold score factor; internal) (E (H+1) + 1)
  have lookup (x : M) (hx : x ≤ E (H+1)) :
      get d x = (get c x + 2) * factor H (ht x) := hd x (lt_succ.mpr hx)
  have cert : Certificate T a b (k+p) H d := by
    intro x tx hn
    have hx := tr.1 x tx
    rw [lookup x (node_bound hx hn)]
    have he := hc x hx hn
    unfold rounded at he
    rw [ite_eq_left tx] at he
    by_cases cap_le : cap a b (k+p) (ht x) ≤ get c x
    · left
      rw [scale_cap ha hab hn]
      exact mul_le_mul_of_nonneg_right (cap_le.trans le_self_add) zero_le
    · have lt : ht x < H := by
        by_contra hn'
        rw [ite_eq_right hn'] at he
        exact cap_le he.ge
      rw [ite_eq_left lt] at he
      have eq : get c x = (get c (2*x) + get c (2*x+1)) / 4 := by
        rcases min_choice (cap a b (k+p) (ht x)) ((get c (2*x) + get c (2*x+1)) / 4) with h | h
        · exact (cap_le (he.trans h).ge).elim
        · exact he.trans h
      refine Or.inr ⟨lt, ?_⟩
      rw [lookup _ (left_bound hx lt), lookup _ (right_bound hx lt),
        ht_left hx, ht_right hx, factor_step lt]
      apply merge_cost
      rw [mul_comm 4]
      exact ((div_le_iff_lt_mul (by norm_num : (0 : M) < 4)).mp eq.ge).le
  obtain ⟨v,hv,hroot⟩ := scale_down tr ha hab cert
  have cut := hb H v hv
  rw [hroot, le_div_iff_mul_le (E_pos _), grid_root,
    lookup _ (node_bound zero_lt_one (by rw [ht_one]; exact zero_le)), ht_one] at cut
  have he : 4 * E (2*H) * E p = (units p + 2) * factor H 0 := by
    unfold factor
    rw [units_add_two, tsub_zero]
    ring
  rw [he] at cut
  exact le_of_add_le_add_right (le_of_mul_le_mul_right cut (E_pos _))

private def split (mass c x z : M) : M :=
  if x = 1 then mass else
    let p := x / 2
    let v := min (get c (2*p)) (4 * get z p)
    if x = 2*p then v else 4 * get z p - v

private theorem half_eq {x y : M} (hy : y = 2*x ∨ y = 2*x+1) : y / 2 = x := by
  have pos : (0 : M) < 2 := by norm_num
  apply le_antisymm
  · apply (div_le_iff_lt_mul pos).mpr
    calc
      y ≤ 2*x+1 := by rcases hy with rfl | rfl; exact le_self_add; exact le_rfl
      _ < (x+1)*2 := by
        rw [show (x+1)*2 = (2*x+1)+1 by ring]
        exact lt_add_of_pos_right _ zero_lt_one
  · apply (le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact le_self_add

private theorem distribute (mass c H : M) :
    ∃ d : M, get d 1 = mass ∧ ∀ x, 0 < x → ht x < H →
      get d (2*x) = min (get c (2*x)) (4 * get d x) ∧
      get d (2*x+1) = 4 * get d x - min (get c (2*x)) (4 * get d x) := by
  obtain ⟨d,hd⟩ := ascend (E (H+1)) (split mass c) (by
    intro g h hg hh
    unfold split
    internal)
  obtain ⟨z,hz,_⟩ := hd 1 (node_bound zero_lt_one (by rw [ht_one]; exact zero_le))
  refine ⟨d, by rw [hz]; simp [split], ?_⟩
  intro x hx hn
  have hx1 : 1 ≤ x := by simpa using (succ_le.mpr hx)
  obtain ⟨l,hl,prev_l⟩ := hd _ (left_bound hx hn)
  obtain ⟨r,hr,prev_r⟩ := hd _ (right_bound hx hn)
  have hl1 := (hx1.trans_lt (before_left hx)).ne'
  have hr1 := (hx1.trans_lt (before_right hx)).ne'
  have hne := (lt_add_of_pos_right (2*x) zero_lt_one).ne'
  constructor
  · rw [hl]
    simp only [split, ite_eq_right hl1, half_eq (x := x) (Or.inl (rfl : 2*x = 2*x)),
      prev_l _ (before_left hx), ite_true]
  · rw [hr]
    simp only [split, ite_eq_right hr1, half_eq (x := x) (Or.inr (rfl : 2*x+1 = 2*x+1)),
      prev_r _ (before_right hx), ite_eq_right hne]

private theorem distribute_props {mass c d : M} (hroot : mass ≤ get c 1)
    (hstep : ∀ x, 0 < x → ht x < H →
      4 * get c x ≤ get c (2*x) + get c (2*x+1))
    (hr : get d 1 = mass) (hlaw : ∀ x, 0 < x → ht x < H →
      get d (2*x) = min (get c (2*x)) (4 * get d x) ∧
      get d (2*x+1) = 4 * get d x - min (get c (2*x)) (4 * get d x)) :
    (∀ x, 0 < x → ht x ≤ H → get d x ≤ get c x) ∧
    ∀ x, 0 < x → ht x < H → get d (2*x) + get d (2*x+1) = 4 * get d x := by
  have child (x : M) (hx : 0 < x) (hn : ht x < H) (le : get d x ≤ get c x) :
      get d (2*x) ≤ get c (2*x) ∧ get d (2*x+1) ≤ get c (2*x+1) := by
    obtain ⟨el,er⟩ := hlaw x hx hn
    rw [el, er]
    exact assign ((mul_le_mul_of_nonneg_left le zero_le).trans (hstep x hx hn))
  constructor
  · have bounds (n : M) : ∀ y ≤ n, 0 < y → ht y ≤ H → get d y ≤ get c y := by
      refine ind (P := fun i => ∀ y ≤ i, 0 < y → ht y ≤ H → get d y ≤ get c y)
        (by internal) (fun _ hy hp => (hp.not_ge hy).elim) ?_ n
      intro i ih y hy hp hn
      have hy1 : 1 ≤ y := by simpa using (succ_le.mpr hp)
      rcases hy1.eq_or_lt with rfl | lt
      · exact hr.le.trans hroot
      obtain ⟨x,hx,he⟩ := child_cases lt
      have use (hxy : x < y) (heq : ht y = ht x + 1) :
          get d (2*x) ≤ get c (2*x) ∧ get d (2*x+1) ≤ get c (2*x+1) := by
        have hs := succ_le.mp (heq.ge.trans hn)
        exact child x hx hs (ih x (lt_succ.mp (hxy.trans_le hy)) hx hs.le)
      rcases he with rfl | rfl
      · exact (use (before_left hx) (ht_left hx)).1
      · exact (use (before_right hx) (ht_right hx)).2
    exact fun x => bounds x x le_rfl
  · intro x hx hn
    obtain ⟨hl,hr'⟩ := hlaw x hx hn
    rw [hl,hr']
    exact add_tsub_cancel_of_le (min_le_right _ _)

theorem finite_flow_at (dt : D T) (tr : Tree T) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Bound T a b k) (p H : M) : ∃ m, F m ∧ TrialAt T a b (k+p) (units p) H m := by
  classical
  obtain ⟨c,hc⟩ := rounding dt a b (k+p) H
  obtain ⟨hcap,hstep⟩ := rounded_properties hc
  obtain ⟨d,hr,hlaw⟩ := distribute (units p) c H
  obtain ⟨le,law⟩ := distribute_props (root_bound tr ha hab hb hc) hstep hr hlaw
  refine ⟨get d, by internal, hr, ?_, law⟩
  intro x hx hn
  obtain ⟨hz,hbnd⟩ := hcap x hx hn
  exact ⟨fun h => le_antisymm ((le x hx hn).trans (hz h).le) zero_le,
    (le x hx hn).trans hbnd⟩

/-- At every internal height there is a coded flow on the dyadic grids with
half the prescribed root mass. -/
theorem finite_flow (dt : D T) (tr : Tree T) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Bound T a b k) (H : M) : ∃ m, F m ∧ Trial T a b k H m := by
  simpa only [Trial, add_zero, units_zero] using finite_flow_at dt tr ha hab hb 0 H

end Positive_Trees.RCA
