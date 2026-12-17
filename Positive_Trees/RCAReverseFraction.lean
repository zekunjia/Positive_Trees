module

public import Positive_Trees.RCAReverseLevel
public import Positive_Trees.RCASlack
import all Positive_Trees.RCAFiniteFlow

@[expose] public section

namespace Positive_Trees.RCA

/-- Preserve the given fraction with the exponent and input bound also fixed. -/
def FixedFraction {M : Type} [Arithmetic M] (S : Set (Set M)) (a b k u v : M) : Prop :=
  ∀ T, Coded S T → Tree T → CutTest S T a b k →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ FractionTest S R a b k u v

namespace Reverse

variable {M : Type} [Model M] {a b k : M} {T : M → Prop} {p : M → M}

private structure Project (a b : M) (p : M → M) : Prop where
  code : F p
  root : p 1 = 1
  pos : ∀ x, 0 < p x
  free : ∀ x, 0 < x → ceil a b (ht x+1) ≠ ceil a b (ht x) →
    p (2*x) = p x ∧ p (2*x+1) = p x
  data : ∀ x, 0 < x → ceil a b (ht x+1) = ceil a b (ht x) →
    p (2*x) = 2*p x ∧ p (2*x+1) = 2*p x+1

private theorem project (a b : M) : ∃ p : M → M, Project a b p := by
  let step (x c : M) := if x = 1 then 1 else
    if ceil a b (ht (x/2)+1) = ceil a b (ht (x/2)) then
      2 * max 1 (get c (x/2)) + (if x = 2*(x/2) then 0 else 1)
    else max 1 (get c (x/2))
  obtain ⟨v,dv,_,vs⟩ := recF (f := fun _ : M => (0 : M))
    (g := fun _ i c => put c i (step i c)) (by internal) (by unfold step; internal)
  let u (x : M) := step x (v 0 x)
  have du : F u := by unfold u step; internal
  have stable (i j : M) : i < j → get (v 0 j) i = u i := by
    refine ind (P := fun z => i < z → get (v 0 z) i = u i) (by internal) ?_ ?_ j
    · exact fun h => ((not_lt_of_ge zero_le) h).elim
    intro n ih h
    rw [vs]
    rcases (lt_succ.mp h).eq_or_lt with rfl|lt
    · exact get_put _ _ _
    rw [get_put_ne _ _ _ lt.ne]
    exact ih lt
  have large (x) : 1 ≤ u x := by
    unfold u step
    split
    · exact le_rfl
    split
    · rw [two_mul]
      exact ((le_max_left _ _).trans le_self_add).trans le_self_add
    exact le_max_left _ _
  have laws (x) (hx : 0 < x) :
      u (2*x) = (if ceil a b (ht x+1) = ceil a b (ht x) then 2*u x else u x) ∧
      u (2*x+1) = (if ceil a b (ht x+1) = ceil a b (ht x) then 2*u x+1 else u x) := by
    have one : 1 ≤ x := by simpa using succ_le.mpr hx
    constructor
    · have h2 : (2*x)/2 = x := half_eq (Or.inl rfl)
      change step _ _ = _
      simp only [step, ite_eq_right (one.trans_lt (before_left hx)).ne', h2, ite_true,
        stable _ _ (before_left hx), max_eq_right (large _),add_zero]
    · have h2 : (2*x+1)/2 = x := half_eq (Or.inr rfl)
      have hn : 2*x+1 ≠ 2*x := (lt_succ.mpr le_rfl).ne'
      change step _ _ = _
      simp only [step, ite_eq_right (one.trans_lt (before_right hx)).ne', h2, ite_eq_right hn,
        stable _ _ (before_right hx), max_eq_right (large _)]
  refine ⟨u,du,by simp [u,step],fun x => zero_lt_one.trans_le (large _),?_,?_⟩
  · intro x hx he
    simpa only [ite_eq_right he] using laws x hx
  intro x hx he
  simpa only [ite_eq_left he] using laws x hx

private def expand (p : M → M) (T : M → Prop) (x : M) := 0 < x ∧ T (p x)

private theorem expanded_tree (hp : Project a b p) (tr : Tree T) : Tree (expand p T) := by
  refine ⟨fun _ h => h.1,fun x h hx => ⟨hx, ?_⟩⟩
  by_cases eq : ceil a b (ht x+1) = ceil a b (ht x)
  · obtain ⟨l,r⟩ := hp.data x hx eq
    refine tr.2 _ ?_ (hp.pos x)
    rcases h with h|h
    · exact Or.inl (l ▸ h.2)
    exact Or.inr (r ▸ h.2)
  obtain ⟨l,r⟩ := hp.free x hx eq
  rcases h with h|h
  · exact l ▸ h.2
  exact r ▸ h.2

private def Cheap (p : M → M) (a b G c n y : M) :=
  ∃ x < E (n+1), At n x ∧ p x = y ∧ get c x < W a b G n

private theorem expanded_bound (hp : Project a b p) (hab : 1 ≤ a ∧ a ≤ b)
    (dt : D T) (tr : Tree T) (inf : Infinite T) (k : M) : Bound (expand p T) a b k := by
  intro H c cut
  have dp := hp.code
  let G := grid k H
  have hg : ceil a b H ≤ G := by
    unfold G grid
    rw [two_mul]
    exact (weight_le hab H).trans ((le_self_add.trans le_add_self).trans le_self_add)
  by_contra! bad
  have root : get c 1 < W a b G 0 := by
    rw [W, weight_zero hab,tsub_zero]
    exact bad.trans_le (E_mono.monotone tsub_le_self)
  have follow (n) (hn : n ≤ H) (x) (hx : At n x) (tx : T (p x))
      (low : get c x < W a b G n) : n < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x := by
    have h := cut x ⟨hx.pos,tx⟩ (hx.eq.trans_le hn)
    rw [hx.eq] at h
    exact h.resolve_left low.not_ge
  have all (n : M) : n ≤ H → ∀ y < E (H+1), T y → ht y + ceil a b n = n →
      Cheap p a b G c n y := by
    refine ind (P := fun j => j ≤ H → ∀ y < E (H+1), T y → ht y + ceil a b j = j →
      Cheap p a b G c j y) (by unfold Cheap At W; internal) ?_ ?_ n
    · intro _ y _ ty eq
      rw [weight_zero hab, add_zero] at eq
      have hy : y < 1+1 := by
        simpa only [zero_add,E_one, one_add_one_eq_two] using ((ht_iff (tr.1 y ty)).mp eq).2
      have yl : 1 ≤ y := by simpa using succ_le.mpr (tr.1 y ty)
      exact ⟨1,at_one.lt,at_one,hp.root.trans (le_antisymm yl (lt_succ.mp hy)),root⟩
    intro j ih le y hy ty eq
    have nj : j ≤ H := le_self_add.trans le
    rcases weight_step hab j with flat|inc
    · rw [flat] at eq
      have pos : 1 < y := by
        by_contra! small
        have yl : 1 ≤ y := by simpa using succ_le.mpr (tr.1 y ty)
        rw [le_antisymm small yl, ht_one, zero_add] at eq
        exact (lt_succ.mpr (le_refl j)).not_ge (eq.symm.trans_le (weight_le hab j))
      obtain ⟨z,hz,branch⟩ := child_cases pos
      have tz : T z := by
        apply tr.2 _ _ hz
        rcases branch with l|r
        · exact Or.inl (l ▸ ty)
        exact Or.inr (r ▸ ty)
      have eh : ht y = ht z+1 := by
        rcases branch with l|r
        · rw [l, ht_left hz]
        rw [r, ht_right hz]
      have ez : ht z + ceil a b j = j := by
        rw [eh, add_right_comm] at eq
        exact add_right_cancel eq
      have zle : z < E (H+1) := by
        apply lt_of_lt_of_le ((ht_iff hz).mp rfl).2
        exact E_mono.monotone (add_le_add_left ((le_self_add.trans_eq ez).trans nj) _)
      obtain ⟨x,_,hx,ex,cx⟩ := ih nj z zle tz ez
      have s := (follow _ nj x hx (by rwa [ex]) cx).2.trans_lt cx
      obtain ⟨l,r⟩ := hp.data x hx.pos (by rwa [hx.eq])
      have w : W a b G (j+1) = W a b G j := by unfold W; rw [flat]
      rcases branch with left|right
      · refine ⟨_,hx.l.lt,hx.l,?_,?_⟩
        · rw [l,ex,left]
        rw [w]; exact le_self_add.trans_lt s
      refine ⟨_,hx.r.lt,hx.r,?_,?_⟩
      · rw [r,ex,right]
      rw [w]; exact le_add_self.trans_lt s
    rw [inc, ← add_assoc] at eq
    obtain ⟨x,_,hx,ex,cx⟩ := ih nj y hy ty (add_right_cancel eq)
    have s := (follow _ nj x hx (by rwa [ex]) cx).2.trans_lt cx
    obtain ⟨l,r⟩ := hp.free x hx.pos (hx.rise inc)
    rw [W_step inc ((weight_mono hab le).trans hg)] at s
    rcases lt_or_ge (get c (2*x)) (W a b G (j+1)) with low|high
    · exact ⟨_,hx.l.lt,hx.l,l.trans ex,low⟩
    exact ⟨_,hx.r.lt,hx.r,r.trans ex,lt_of_not_ge (fun h => s.not_ge (add_le_add high h))⟩
  obtain ⟨y,ty,ey⟩ := inf (H-ceil a b H)
  have hy : y < E (H+1) :=
    ((ht_iff (tr.1 y ty)).mp ey).2.trans_le (E_mono.monotone (add_le_add_left tsub_le_self _))
  obtain ⟨x,_,hx,ex,cx⟩ := all H le_rfl y hy ty
    (by rw [ey,tsub_add_cancel_of_le (weight_le hab H)])
  exact lt_irrefl H (follow H le_rfl x hx (by rwa [ex]) cx).1

private theorem next_flat (hab : 1 ≤ a ∧ a ≤ b) (less : a < b) (n : M) :
    ∃ d, ceil a b (n+d+1) = ceil a b (n+d) := by
  by_contra! avoid
  have eq (d : M) : ceil a b (n+d) = ceil a b n + d := by
    refine ind (P := fun j => ceil a b (n+j) = ceil a b n + j) (by internal) ?_ ?_ d
    · simp
    intro t ih
    rw [← add_assoc,(weight_step hab (n+t)).resolve_left (avoid t),ih,add_assoc]
  have one : 1 ≤ b := hab.1.trans hab.2
  have hb := zero_lt_one.trans_le one
  obtain ⟨d,h⟩ := exists_add_of_le (show n ≤ b*(n+1) from
    le_self_add.trans (le_mul_of_one_le_left zero_le one))
  have low : d ≤ a*(n+1) := by
    have cap : ceil a b (b*(n+1)) ≤ a*(n+1) :=
      (ceil_le hb).mpr (le_of_eq (mul_left_comm a b _))
    rw [h,eq] at cap
    exact le_add_self.trans cap
  have lt : b*(n+1) < (a+1)*(n+1) := by
    rw [h,add_mul,one_mul,add_comm n]
    exact add_lt_add_of_le_of_lt low (lt_succ.mpr le_rfl)
  exact lt.not_ge (mul_le_mul_of_nonneg_right (succ_le.mpr less) zero_le)

private theorem project_path (hp : Project a b p) (ha : 1 ≤ a) (lt : a < b)
    {f : M → M} (hf : F f) (path : Path (expand p T) f) :
    ∃ g : M → M, F g ∧ Path T g := by
  have dp := hp.code
  obtain ⟨d,dd,hd,mn⟩ := leastF
    (P := fun n j => ceil a b (n+j+1) = ceil a b (n+j)) (by internal)
    (next_flat ⟨ha,lt.le⟩ lt)
  obtain ⟨u,du,z,s⟩ := recF (f := fun _ : M => (0:M))
    (g := fun _ _ i => i + d i + 1) (by internal) (by internal)
  have pos (x) := (path.2.1 x).1
  have heights (n : M) : ht (f n) = n := by
    refine ind (P := fun j => ht (f j) = j) (by internal) ?_ ?_ n
    · rw [path.1,ht_one]
    intro j ih
    rcases path.2.2 j with h|h
    · rw [h,ht_left (pos j),ih]
    rw [h,ht_right (pos j),ih]
  have wait (n j : M) : j ≤ d n → p (f (n+j)) = p (f n) := by
    refine ind (P := fun y => y ≤ d n → p (f (n+y)) = p (f n)) (by internal) ?_ ?_ j
    · simp
    intro y ih h
    have ne : ceil a b (n+y+1) ≠ ceil a b (n+y) :=
      fun eq => (succ_le.mp h).not_ge (mn n y eq)
    obtain ⟨l,r⟩ := hp.free _ (pos (n+y)) (by rwa [heights])
    rw [← add_assoc]
    rcases path.2.2 (n+y) with eq|eq
    · rw [eq,l,ih (le_self_add.trans h)]
    rw [eq,r,ih (le_self_add.trans h)]
  refine ⟨fun i => p (f (u 0 i)),by internal,?_,fun i => (path.2.1 _).2,?_⟩
  · change p (f (u 0 0)) = 1
    rw [z,path.1,hp.root]
  intro i
  let n := u 0 i
  change p (f (u 0 (i+1))) = 2*p (f n) ∨ p (f (u 0 (i+1))) = 2*p (f n)+1
  rw [s]
  change p (f (n+d n+1)) = 2*p (f n) ∨ p (f (n+d n+1)) = 2*p (f n)+1
  obtain ⟨l,r⟩ := hp.data _ (pos (n+d n)) (by rw [heights]; exact hd n)
  rcases path.2.2 (n+d n) with eq|eq
  · left
    rw [eq,l,wait n (d n) le_rfl]
  right
  rw [eq,r,wait n (d n) le_rfl]

end Reverse

open Reverse

/-- Even for one fixed rational exponent strictly below one and fixed k,
preserving any fixed positive rational fraction less than one is equivalent to WKL. -/
theorem fixed_fraction_iff {M : Type} [Arithmetic M] {S : Set (Set M)}
    (r : ModelsRCA0 S) {a b k u v : M} (ha : 1 ≤ a) (lt : a < b)
    (hu : 0 < u) (hv : u < v) :
    FixedFraction S a b k u v ↔ WeakKonig S := by
  refine ⟨?_,fun w T dt tr ht => preserve_fractions r w u v hu hv T dt tr a b k ha lt.le ht⟩
  let _ : Model M := r.model
  intro h T dt tr inf
  obtain ⟨p,hp⟩ := project a b
  have code := hp.code
  have coded : D T := dt
  have de : Coded S (expand p T) := show D (expand p T) by unfold expand; internal
  have te := expanded_tree hp tr
  have he := expanded_bound hp ⟨ha,lt.le⟩ coded tr inf k
  obtain ⟨R,dr,sub,pr,_⟩ := h _ de te ((cutTest_iff r de te).mpr he)
  obtain ⟨f,df,hf,_⟩ := perfect_table (T := R) dr pr
  apply (path_iff_bitPath T).mp
  apply project_path (f := f 0) hp ha lt (by internal)
  exact ⟨(hf 0).1, fun i => sub _ ((hf 0).2.1 i), (hf 0).2.2⟩

end Positive_Trees.RCA
