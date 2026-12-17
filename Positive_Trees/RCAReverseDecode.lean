module

public import Positive_Trees.RCAReverseLevel
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

private theorem first_event (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (nontriv : a < b ∨ 0 < k) :
    ∃ x, 0 < x ∧ u (2*x) = spine 1 ∧ u (2*x+1) = fork 0 := by
  have hb := zero_lt_one.trans_le (hab.1.trans hab.2)
  have ex : ∃ n, ready a b k n := by
    by_cases hz : k = 0
    · have lt := nontriv.resolve_right (by rw [hz]; exact lt_irrefl _)
      by_contra h
      have eq : ∀ n, ceil a b n = n := by
        apply ind
        · internal
        · exact weight_zero hab
        intro n ih
        have inc := (weight_step hab n).resolve_left fun flat => h ⟨n, .inl ⟨hz,flat⟩⟩
        rw [inc, ih]
      have bound := (ceil_le (a := a) (n := b) (j := a) hb).mpr (mul_comm a b).le
      rw [eq b] at bound
      exact lt.not_ge bound
    exact ⟨b*k, .inr ⟨hz, (weight_grow hab k).trans (weight_mono hab le_self_add)⟩⟩
  obtain ⟨f, _, hf, hm⟩ := leastF (P := fun (_ : M) n => ready a b k n)
    (by unfold ready; internal) (fun _ => ex)
  have du := lab.code
  have init : ∀ n, n ≤ f 0 → u (E n) = start := by
    apply ind
    · internal
    · intro _; rw [E_zero, lab.root]
    intro n ih le
    have hn : ¬ ready a b k (ht (E n)) := by
      rw [(ht_iff (E_pos n)).mpr ⟨le_rfl, E_mono (lt_succ.mpr le_rfl)⟩]
      exact fun hr => (succ_le.mp le).not_ge (hm 0 n hr)
    rw [E_succ]
    exact (lab.wait (E_pos n) (ih (le_self_add.trans le)) hn).1
  refine ⟨E (f 0), E_pos _, lab.first (E_pos _) (init _ le_rfl) ?_⟩
  rw [(ht_iff (E_pos (f 0))).mpr ⟨le_rfl, E_mono (lt_succ.mpr le_rfl)⟩]
  exact hf _

private theorem advance_exists (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    {R : M → Prop} (dr : D R) (tree : Tree R) :
    ∃ g : M → M, F g ∧ ∀ x, 0 < x → u x ≠ start →
      0 < g x ∧ u (g x) = u x ∧ ceil a b (ht (g x)+1) ≠ ceil a b (ht (g x)) ∧
      (R (g x) → R x) := by
  have ex (x : M) : ∃ n, ceil a b (ht x+n+1) ≠ ceil a b (ht x+n) := by
    by_contra! flat
    have eq : ∀ n, ceil a b (ht x+n) = ceil a b (ht x) := by
      apply ind
      · internal
      · rw [add_zero]
      intro n ih
      rw [← add_assoc, flat, ih]
    have h := (weight_grow hab (ceil a b (ht x)+1)).trans
      (weight_mono hab (le_add_self : _ ≤ ht x + _))
    rw [eq] at h
    exact (lt_succ.mpr le_rfl).not_ge h
  obtain ⟨f, df, hf, hm⟩ := leastF
    (P := fun x n => ceil a b (ht x+n+1) ≠ ceil a b (ht x+n))
    (by internal) ex
  refine ⟨fun x => E (f x)*x, by internal, ?_⟩
  intro x hx hn
  have du := lab.code
  have upto : ∀ n, n ≤ f x → ht (E n*x) = ht x+n ∧ u (E n*x) = u x ∧
      (R (E n*x) → R x) := by
    apply ind
    · internal
    · intro _; simp
    intro n ih le
    obtain ⟨height, label, prev⟩ := ih (le_self_add.trans le)
    have pos := mul_pos (E_pos n) hx
    have flat : ceil a b (ht (E n*x)+1) = ceil a b (ht (E n*x)) := by
      rw [height]
      exact Classical.byContradiction fun ne => (succ_le.mp le).not_ge (hm _ _ ne)
    rw [E_succ, mul_assoc, ht_left pos, height, ← add_assoc]
    refine ⟨rfl, (lab.idle pos (label ▸ hn) flat).1.trans label, ?_⟩
    exact fun h => prev (tree.2 _ (.inl h) pos)
  obtain ⟨height, label, prev⟩ := upto _ le_rfl
  exact ⟨mul_pos (E_pos _) hx, label, by rw [height]; exact hf x, prev⟩

variable {R : M → Prop} {g : M → M}

private def Advance (a b : M) (u : M → M) (R : M → Prop) (g : M → M) :=
  ∀ x, 0 < x → u x ≠ start →
    0 < g x ∧ u (g x) = u x ∧ ceil a b (ht (g x)+1) ≠ ceil a b (ht (g x)) ∧
    (R (g x) → R x)

private theorem probes (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (nontriv : a < b ∨ 0 < k) (dg : F g) (go : Advance a b u R g) :
    ∃ f : M → M, F f ∧ ∀ i, 0 < f i ∧ u (f i) = hi i 0 := by
  obtain ⟨x, hx, hl, hr⟩ := first_event lab hab nontriv
  obtain ⟨s, ds, s0, ss⟩ := recF (f := fun _ => 2*x) (g := fun _ _ y => 2*g y)
    (by internal) (by internal)
  have du := lab.code
  have track : ∀ n, 0 < s 0 n ∧ u (s 0 n) = spine (n+1) := by
    apply ind
    · unfold spine; internal
    · rw [s0, zero_add]; exact ⟨left_pos hx, hl⟩
    intro n ih
    obtain ⟨hp, eq, inc, _⟩ := go _ ih.1 (by rw [ih.2]; norm_num [spine,start,pair_inj])
    rw [ss]
    exact ⟨left_pos hp, (lab.spine_step hp (eq.trans ih.2) inc).1⟩
  let f (i : M) := if i = 0 then 2*x+1 else 2*g (s 0 (i-1))+1
  have df : F f := by unfold f; internal
  have hf (i : M) : 0 < f i ∧ u (f i) = fork i := by
    unfold f
    split
    · next he => rw [he]; exact ⟨right_pos hx, hr⟩
    · next he =>
      obtain ⟨hp, eq⟩ := track (i-1)
      obtain ⟨hp', eq', inc, _⟩ := go _ hp (by rw [eq]; norm_num [spine,start,pair_inj])
      have le : 1 ≤ i := by simpa using succ_le.mpr (lt_of_le_of_ne zero_le (Ne.symm he))
      rw [tsub_add_cancel_of_le le] at eq
      exact ⟨right_pos hp', (lab.spine_step hp' (eq'.trans eq) inc).2⟩
  refine ⟨fun i => 2*g (f i)+1, by internal, fun i => ?_⟩
  obtain ⟨hp, eq⟩ := hf i
  obtain ⟨hp', eq', inc, _⟩ := go _ hp (by rw [eq]; norm_num [fork,start,pair_inj])
  exact ⟨right_pos hp', (lab.fork_step hp' (eq'.trans eq) inc).2⟩

private theorem probe_hit (lab : Lab a b k P u) (dg : F g) (go : Advance a b u R g)
    (dr : D R) (tr : Tree R) (live : ∀ x, 0 < x → u x = full → R x)
    {x i : M} (hx : 0 < x) (hs : u x = hi i 0) (hit : ∃ t, P i t) : R x := by
  obtain ⟨s, ds, s0, ss⟩ := recF (f := fun _ => x) (g := fun _ _ y => 2*g y)
    (by internal) (by internal)
  have du := lab.code
  have track : ∀ n, 0 < s 0 n ∧ u (s 0 n) = hi i n ∧ (R (s 0 n) → R x) := by
    apply ind
    · unfold hi; internal
    · rw [s0]; exact ⟨hx, hs, id⟩
    intro n ih
    obtain ⟨hp, eq, inc, prev⟩ :=
      go _ ih.1 (by rw [ih.2.1]; norm_num [hi,start,pair_inj])
    rw [ss]
    exact ⟨left_pos hp, (lab.hi_step hp (eq.trans ih.2.1) inc).1,
      fun h => ih.2.2 (prev (tr.2 _ (.inl h) hp))⟩
  obtain ⟨t, ht⟩ := hit
  obtain ⟨hp, eq, prev⟩ := track t
  obtain ⟨hp', eq', inc, back⟩ := go _ hp (by rw [eq]; norm_num [hi,start,pair_inj])
  have hr := (lab.hi_step hp' (eq'.trans eq) inc).2
  rw [ite_eq_left (show seen P i t from ⟨t, le_rfl, ht⟩)] at hr
  exact prev (back (tr.2 _ (.inr (live _ (right_pos hp') hr)) hp'))

private theorem probe_miss (lab : Lab a b k P u) (dr : D R)
    (sub : ∀ x, R x → Tr u x) (pr : Perfect R) {x i : M}
    (hx : 0 < x) (hs : u x = hi i 0) (miss : ¬ ∃ t, P i t) : ¬ R x := by
  have step (y t : M) (hy : 0 < y) (hu : u y = hi i t) :
      u (2*y+1) = dead ∧ (u (2*y) = hi i t ∨ u (2*y) = hi i (t+1)) := by
    by_cases flat : ceil a b (ht y+1) = ceil a b (ht y)
    · obtain ⟨hl, hr⟩ := lab.idle hy (by rw [hu]; norm_num [hi, start, pair_inj]) flat
      exact ⟨hr, Or.inl (hl.trans hu)⟩
    have no : ¬seen P i t := fun ⟨d, _, h⟩ => miss ⟨d,h⟩
    obtain ⟨hl, hr⟩ := lab.hi_step hy hu flat
    rw [ite_eq_right no] at hr
    exact ⟨hr, Or.inr hl⟩
  have du := lab.code
  have track : ∀ d, ∀ y < (x+1)*E d, x*E d ≤ y → R y → ∃ t ≤ d, u y = hi i t := by
    apply ind
    · unfold hi; internal
    · intro y hu hl _
      rw [E_zero, mul_one] at hu hl
      rw [le_antisymm (lt_succ.mp hu) hl]
      exact ⟨0, le_rfl, hs⟩
    intro d ih y hu hl hy
    rw [E_succ, mul_left_comm] at hl hu
    have lo : 1 ≤ x * E d := by simpa using succ_le.mpr (mul_pos hx (E_pos d))
    have h2 : 1 < 2*(x*E d) := by
      apply one_lt_two.trans_le
      simpa using mul_le_mul_of_nonneg_left lo (zero_le : (0 : M) ≤ 2)
    obtain ⟨p, hp, child⟩ := child_cases (h2.trans_le hl)
    have ylo : 2*p ≤ y := by
      rcases child with rfl | rfl
      · exact le_rfl
      · exact le_self_add
    have yup : y < 2*(p+1) := by
      rw [mul_add, mul_one]
      rcases child with rfl | rfl
      · exact lt_add_of_pos_right _ zero_lt_two
      · exact add_lt_add_right one_lt_two _
    have pl : x * E d ≤ p := by
      by_contra! h
      exact yup.not_ge ((mul_le_mul_of_nonneg_left (succ_le.mpr h) zero_le).trans hl)
    have pu : p < (x+1)*E d := by
      by_contra! h
      exact hu.not_ge ((mul_le_mul_of_nonneg_left h zero_le).trans ylo)
    have hR : R p := by
      apply pr.1.2 p _ hp
      rcases child with rfl|rfl
      · exact Or.inl hy
      · exact Or.inr hy
    obtain ⟨t, ht, ht'⟩ := ih p pu pl hR
    obtain ⟨dead', cases⟩ := step p t hp ht'
    rcases child with rfl|rfl
    · exact cases.elim (fun eq => ⟨t, ht.trans le_self_add, eq⟩)
        (fun eq => ⟨t+1, add_le_add_left ht 1, eq⟩)
    exact ((sub _ hy).2 dead').elim
  intro hit
  obtain ⟨y, ⟨d, _, hl, hu⟩, h0, h1⟩ := pr.2.2.2 x hit
  have hy := (mul_pos hx (E_pos _)).trans_le hl
  obtain ⟨t, _, ht⟩ := track _ _ hu hl (pr.1.2 _ (.inl h0) hy)
  exact (sub _ h1).2 (step y t hy ht).1

/-- The decision at every designated probe recovers the corresponding
existential projection from an exact perfect subtree. -/
theorem decode (lab : Lab a b k P u) (hab : 1 ≤ a ∧ a ≤ b)
    (nontriv : a < b ∨ 0 < k) (dr : D R) (sub : ∀ x, R x → Tr u x)
    (pr : Perfect R) (live : ∀ x, 0 < x → u x = full → R x) :
    D (fun i => ∃ t, P i t) := by
  obtain ⟨g, dg, go⟩ := advance_exists lab hab dr pr.1
  obtain ⟨f, df, hf⟩ := probes lab hab nontriv dg go
  have eq : (fun i => ∃ t, P i t) = (fun i => R (f i)) := by
    funext i
    apply propext
    obtain ⟨hp, hu⟩ := hf i
    exact ⟨probe_hit lab dg go dr pr.1 live hp hu, fun h =>
      Classical.byContradiction fun hn => probe_miss lab dr sub pr hp hu hn h⟩
  rw [eq]
  exact Model.c_mem dr df

end Positive_Trees.RCA.Reverse
