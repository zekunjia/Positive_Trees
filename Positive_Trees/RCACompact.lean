module

public import Positive_Trees.RCABase

public section

namespace Positive_Trees.RCA.Compact

variable {M : Type} [Model M] {T : M → Prop} {a b k n x y w v d mass : M}

private def stop (k x : M) := x * (k + x + 4)

private def width (k x : M) := grid k x + 1

private theorem stop_succ (k x : M) : stop k (x+1) = stop k x + width k (x+1) := by
  unfold stop width grid
  ring

private theorem stop_mono (k : M) : Monotone (stop k) := by
  intro i j h
  unfold stop
  gcongr <;> exact zero_le

private theorem le_stop (k x : M) : x ≤ stop k x := by
  refine le_mul_of_one_le_right zero_le ?_
  exact (show (1 : M) ≤ 4 by norm_num).trans le_add_self

private theorem height_lt (hx : 0 < x) : ht x < x :=
  (lt_E (ht x)).trans_le ((ht_iff hx).mp rfl).1

private theorem div_E_zero (x : M) : x/E 0 = x := by
  apply le_antisymm
  · rw [div_le_iff_lt_mul (E_pos _), E_zero, mul_one]
    exact lt_succ.mpr le_rfl
  · rw [le_div_iff_mul_le (E_pos _), E_zero, mul_one]

private theorem div_append (v r d : M) (h : r < E d) : (v*E d+r)/E d = v := by
  apply le_antisymm
  · rw [div_le_iff_lt_mul (E_pos d), add_mul, one_mul]
    exact add_lt_add_right h _
  · rw [le_div_iff_mul_le (E_pos d)]
    exact le_self_add

private theorem div_div (w e d : M) : w/E e/E d = w/E (d+e) := by
  apply le_antisymm
  · rw [le_div_iff_mul_le (E_pos _), E_add, ← mul_assoc, ← le_div_iff_mul_le (E_pos _),
      ← le_div_iff_mul_le (E_pos _)]
  · rw [le_div_iff_mul_le (E_pos _), le_div_iff_mul_le (E_pos _), mul_assoc, ← E_add,
      ← le_div_iff_mul_le (E_pos _)]

private theorem prefix_height (hw : 0 < w) (hh : ht w = n+d) :
    0 < w/E d ∧ ht (w/E d) = n := by
  obtain ⟨lo,hi⟩ := (ht_iff hw).mp hh
  rw [E_add, ← le_div_iff_mul_le (E_pos d)] at lo
  have pos := (E_pos n).trans_le lo
  refine ⟨pos, (ht_iff pos).mpr ⟨lo, ?_⟩⟩
  rw [← not_le, le_div_iff_mul_le (E_pos d), ← E_add, add_right_comm]
  exact hi.not_ge

private theorem append_height (hv : 0 < v) (hh : ht v = n) (r : M) (hr : r < E d) :
    0 < v*E d+r ∧ ht (v*E d+r) = n+d := by
  obtain ⟨lo,hi⟩ := (ht_iff hv).mp hh
  have pos := (mul_pos hv (E_pos d)).trans_le (le_self_add (b := r))
  refine ⟨pos, (ht_iff pos).mpr ⟨?_, ?_⟩⟩
  · rw [E_add, ← le_div_iff_mul_le (E_pos d), div_append _ _ _ hr]
    exact lo
  · rw [add_right_comm n d 1, E_add, ← not_le, ← le_div_iff_mul_le (E_pos d),
      div_append _ _ _ hr]
    exact hi.not_ge

private def read (k w x : M) : M :=
  let t := w/E (ht w - stop k x)
  t - (t/E (width k x))*E (width k x)

private theorem read_prefix (k : M) (hw : 0 < w) (hh : ht w = n+d) (hx : stop k x ≤ n) :
    read k (w/E d) x = read k w x := by
  have h := (prefix_height hw hh).2
  unfold read
  dsimp only
  rw [h, hh, div_div, tsub_add_eq_add_tsub hx]

private theorem read_child (k : M) (hv : 0 < v) (he : w = 2*v ∨ w = 2*v+1)
    (hx : stop k x ≤ ht v) : read k w x = read k v x := by
  have spec : 0 < w ∧ ht w = ht v + 1 ∧ w/E 1 = v := by
    rcases he with rfl|rfl
    · refine ⟨mul_pos zero_lt_two hv, ht_left hv, ?_⟩
      simpa [mul_comm] using div_append v 0 1 (E_pos 1)
    · refine ⟨(mul_pos zero_lt_two hv).trans_le le_self_add, ht_right hv, ?_⟩
      simpa [mul_comm] using div_append v 1 1 (lt_E 1)
  rw [← read_prefix k spec.1 spec.2.1 hx, spec.2.2]

private def Tests (T : M → Prop) (a b k mass w : M) : Prop :=
  0 < w ∧ (stop k 1 ≤ ht w → read k w 1 = mass) ∧
    ∀ x ≤ ht w, 0 < x → stop k x ≤ ht w →
      (¬T x → read k w x = 0) ∧ read k w x ≤ cap a b k (ht x) ∧
      (stop k (2*x+1) ≤ ht w → read k w (2*x) + read k w (2*x+1) = 4 * read k w x)

private theorem tests_coded (dt : D T) (a b k mass : M) : D (Tests T a b k mass) := by
  unfold Tests stop read width cap grid
  internal

private theorem tests_tree (T : M → Prop) (a b k mass : M) : Tree (Tests T a b k mass) := by
  refine ⟨fun _ h => h.1, fun v h hv => ?_⟩
  obtain ⟨w,he,hw⟩ : ∃ w, (w = 2*v ∨ w = 2*v+1) ∧ Tests T a b k mass w := by
    rcases h with h|h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have len : ht v ≤ ht w := by
    rcases he with rfl|rfl
    · rw [ht_left hv]; exact le_self_add
    · rw [ht_right hv]; exact le_self_add
  refine ⟨hv,fun h => ?_, fun x hx xp hl => ?_⟩
  · rw [← read_child k hv he h]
    exact hw.2.1 (h.trans len)
  · obtain ⟨h0,hc,hs⟩ := hw.2.2 x (hx.trans len) xp (hl.trans len)
    rw [← read_child k hv he hl]
    refine ⟨h0, hc, fun hh => ?_⟩
    have h₂ : stop k (2*x) ≤ ht v := (stop_mono k (le_self_add)).trans hh
    rw [← read_child k hv he hh, ← read_child k hv he h₂]
    exact hs (hh.trans len)

private theorem fit {m : M → M} (hm : TrialAt T a b k mass n m)
    (hx : 0 < x) (hl : x ≤ n) : m x < E (width k x) := by
  have ht := height_lt hx
  refine (hm.2.1 x hx (ht.le.trans hl)).2.trans_lt (E_mono ?_)
  unfold width grid
  apply lt_succ.mpr
  apply tsub_le_self.trans
  gcongr
  exact zero_le

private theorem write_read {m : M → M} (hf : F m) (hm : TrialAt T a b k mass n m) :
    ∃ w, 0 < w ∧ ht w = stop k n ∧ ∀ x ≤ n, 0 < x → read k w x = m x := by
  obtain ⟨u,hu,h0,hs⟩ := recF (f := fun _ : M => (1 : M))
    (g := fun _ i w => w*E (width k (i+1)) + m (i+1)) (by internal)
    (by unfold width grid; internal)
  let v (i : M) := u 0 i
  have hv : F v := c_comp₂ hu (Model.c_const 0) Model.c_id
  have vz : v 0 = 1 := h0 _
  have vs (i : M) : v (i+1) = v i * E (width k (i+1)) + m (i+1) := hs _ _
  let P (i : M) := i ≤ n → 0 < v i ∧ ht (v i) = stop k i ∧
    ∀ x ≤ i, 0 < x → read k (v i) x = m x
  have hp : D P := by unfold P stop read width grid; internal
  have base : P 0 := by
    intro _
    refine ⟨by rw [vz]; exact zero_lt_one, by simp [vz, stop], ?_⟩
    exact fun x hx h => (h.not_ge hx).elim
  have step (i : M) (ih : P i) : P (i+1) := by
    intro le
    obtain ⟨vi,hi,old⟩ := ih (le_self_add.trans le)
    have fits := fit hm (show 0 < i+1 from zero_le.trans_lt (lt_succ.mpr le_rfl)) le
    have nh := append_height vi hi _ fits
    rw [vs, stop_succ]
    refine ⟨nh.1,nh.2,fun x hx xp => ?_⟩
    rcases hx.eq_or_lt with rfl|h
    · unfold read
      dsimp only
      rw [nh.2, stop_succ, tsub_self, div_E_zero, div_append _ _ _ fits, add_tsub_cancel_left]
    · have hl := lt_succ.mp h
      rw [← read_prefix k nh.1 nh.2 (stop_mono k hl), div_append _ _ _ fits]
      exact old x hl xp
  exact ⟨_, ind hp base step n le_rfl⟩

private theorem tests_infinite (fin : ∀ H, ∃ m, F m ∧ TrialAt T a b k mass H m) :
    Infinite (Tests T a b k mass) := by
  intro n
  obtain ⟨m,hf,hm⟩ := fin n
  obtain ⟨w,hw,hh,hr⟩ := write_read hf hm
  let d := stop k n - n
  have hd : ht w = n + d := hh.trans (add_tsub_cancel_of_le (le_stop k n)).symm
  obtain ⟨pos,len⟩ := prefix_height hw hd
  have same {i : M} (hi : 0 < i) (hl : stop k i ≤ n) :
      read k (w/E d) i = m i :=
    (read_prefix k hw hd hl).trans (hr _ ((le_stop k i).trans hl) hi)
  refine ⟨_, ⟨pos, fun h => ?_, fun x hx xp hl => ?_⟩, len⟩
  · exact (same zero_lt_one (h.trans_eq len)).trans hm.1
  · have lt := (height_lt xp).trans_le (hx.trans_eq len)
    rw [same xp (hl.trans_eq len)]
    have pair := hm.2.1 x xp lt.le
    refine ⟨pair.1, pair.2, fun hz => ?_⟩
    have h₁ := hz.trans_eq len
    have h₂ := (stop_mono k (show 2*x ≤ 2*x+1 from le_self_add)).trans h₁
    have hx₂ := mul_pos zero_lt_two xp
    rw [same hx₂ h₂, same (hx₂.trans_le le_self_add) h₁]
    exact hm.2.2 x xp lt

private theorem path_height {f : M → M} (hf : F f) (hp : Path (Tests T a b k mass) f)
    (n : M) : ht (f n) = n := by
  refine ind (P := fun i => ht (f i) = i) (by internal) (by simp [hp.1]) ?_ n
  intro i hi
  have pos := (hp.2.1 i).1
  rcases hp.2.2 i with h|h
  · rw [h,ht_left pos,hi]
  · rw [h,ht_right pos,hi]

private theorem path_read {f : M → M} (hf : F f) (hp : Path (Tests T a b k mass) f)
    {i x : M} (hi : stop k x ≤ i) : read k (f i) x = read k (f (stop k x)) x := by
  obtain ⟨j,rfl⟩ := exists_add_of_le hi
  refine ind (P := fun j => read k (f (stop k x+j)) x = read k (f (stop k x)) x)
    (by unfold read stop width grid; internal) (by rw [add_zero]) ?_ j
  intro t h
  have len := path_height hf hp (stop k x+t)
  rw [← add_assoc]
  exact (read_child k (hp.2.1 _).1 (hp.2.2 _) (le_self_add.trans_eq len.symm)).trans h

private theorem path_trial {f : M → M} (hf : F f) (hp : Path (Tests T a b k mass) f) (H : M) :
    TrialAt T a b k mass H (fun x => read k (f (stop k x)) x) := by
  refine ⟨(hp.2.1 _).2.1 (path_height hf hp (stop k 1)).symm.le, ?_, ?_⟩
  · intro x xp _
    have len := (path_height hf hp (stop k x)).symm.le
    have hs := (hp.2.1 _).2.2 x ((le_stop k x).trans len) xp len
    exact ⟨hs.1, hs.2.1⟩
  · intro x xp _
    let i := stop k (2*x+1)
    have len : i ≤ ht (f i) := (path_height hf hp i).symm.le
    have lx : stop k x ≤ i := stop_mono k (by rw [two_mul]; exact le_self_add.trans le_self_add)
    have l₂ : stop k (2*x) ≤ i := stop_mono k le_self_add
    have test := (hp.2.1 _).2.2 x ((le_stop k x).trans (lx.trans len)) xp (lx.trans len)
    have law := test.2.2 len
    rw [path_read hf hp lx, path_read hf hp l₂] at law
    exact law

end Positive_Trees.RCA.Compact

namespace Positive_Trees.RCA

open Compact

theorem compact_flow_at {M : Type} [Model M] {T : M → Prop} {a b k mass : M}
    (w : WKL M) (dt : D T) (fin : ∀ H, ∃ m, F m ∧ TrialAt T a b k mass H m) :
    ∃ m, F m ∧ ∀ H, TrialAt T a b k mass H m := by
  obtain ⟨f,hf,hp⟩ := w _ (tests_coded dt a b k mass) (tests_tree T a b k mass) (tests_infinite fin)
  refine ⟨_, ?_, path_trial hf hp⟩
  unfold Compact.read stop width grid
  internal

/-- Weak König's lemma yields a single coded flow satisfying every finite trial. -/
theorem compact_flow {M : Type} [Model M] {T : M → Prop} {a b k : M}
    (w : WKL M) (dt : D T) (fin : ∀ H, ∃ m, F m ∧ Trial T a b k H m) :
    ∃ m, F m ∧ ∀ H, Trial T a b k H m := compact_flow_at w dt fin

end Positive_Trees.RCA
