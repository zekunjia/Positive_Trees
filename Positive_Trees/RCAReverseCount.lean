module

public import Positive_Trees.RCAReverseLevel
import all Positive_Trees.RCAFiniteFlow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Positive_Trees.RCA.Reverse

variable {M : Type} [Model M] {a b k : M} {P : M → M → Prop} {u : M → M}
open Classical

/-- The entry at x counts descendants at level H by adding the two child counts. -/
structure Counts {M : Type} [Arithmetic M] (T : M → Prop) (H c : M) : Prop where
  off : ∀ x, 0 < x → ht x ≤ H → ¬ T x → get c x = 0
  tip : ∀ x, 0 < x → ht x = H → T x → get c x = 1
  add : ∀ x, 0 < x → ht x < H → get c x = get c (2*x) + get c (2*x+1)

variable {T R : M → Prop} {H c d x : M}

theorem counts (dt : D T) (tr : Tree T) (H : M) : ∃ c, Counts T H c := by
  let f (x z : M) := if ht x < H then get z (2*x) + get z (2*x+1) else if T x then 1 else 0
  obtain ⟨c,hc⟩ := descend (E (H+1)) f (by intro g h hg hh; unfold f; internal)
  have tip (x) (hx : 0 < x) (eq : ht x = H) : get c x = if T x then 1 else 0 := by
    obtain ⟨z,hz,_⟩ := hc _ (node_bound hx eq.le)
    rw [hz]
    simp [f,eq]
  have step (x) (hx : 0 < x) (lt : ht x < H) :
      get c x = get c (2*x) + get c (2*x+1) := by
    obtain ⟨z,hz,prev⟩ := hc _ (node_bound hx lt.le)
    rw [hz]
    unfold f
    rw [ite_eq_left lt, prev _ (before_left hx) (left_bound hx lt),
      prev _ (before_right hx) (right_bound hx lt)]
  have off (n) (hn : n ≤ H) : All n (fun x => ¬ T x → get c x = 0) := by
    refine back (H := H) (fun j => All j (fun x => ¬ T x → get c x = 0))
      (by unfold All At; internal) ?_ n hn
    intro m hm ih x _ hx no
    rcases hm.eq_or_lt with eq|lt
    · rw [tip x hx.pos (hx.eq.trans eq),ite_eq_right no]
    rw [step x hx.pos (hx.eq.trans_lt lt),
      hx.l.use (ih lt) (fun h => no (tr.2 x (.inl h) hx.pos)),
      hx.r.use (ih lt) (fun h => no (tr.2 x (.inr h) hx.pos)),add_zero]
  exact ⟨c, fun x hx le => At.use ⟨hx,rfl⟩ (off _ le),
    fun x hx eq tx => by rw [tip x hx eq,ite_eq_left tx],step⟩

theorem Counts.minimum (ct : Counts T H c) (tr : Tree T) (hc : Bound T a b k)
    (hab : 1 ≤ a ∧ a ≤ b) (hk : k ≤ ceil a b H) : E (ceil a b H - k) ≤ get c 1 := by
  let unit := E (grid k H - ceil a b H)
  obtain ⟨d,hd⟩ := tab (f := fun x => get c x * unit) (by internal) (E (H+1)+1)
  have h (x) (hx : 0 < x) (le : ht x ≤ H) : get d x = get c x * unit :=
    hd x (lt_succ.mpr (node_bound hx le))
  have low : E (grid k H - k) ≤ get d 1 := by
    apply hc
    intro x tx le
    have hx := tr.1 x tx
    rw [h x hx le]
    rcases le.eq_or_lt with eq|lt
    · left
      rw [ct.tip x hx eq tx, one_mul, eq]
    right
    refine ⟨lt,?_⟩
    rw [ct.add x hx lt, add_mul, hd _ (lt_succ.mpr (left_bound hx lt)),
      hd _ (lt_succ.mpr (right_bound hx lt))]
  have hG : ceil a b H ≤ grid k H := by
    unfold grid
    rw [two_mul]
    exact (weight_le hab H).trans ((le_self_add.trans le_add_self).trans le_self_add)
  rw [h _ zero_lt_one (by simp)] at low
  apply le_of_mul_le_mul_right _ (E_pos (grid k H - ceil a b H))
  rw [← E_add, add_comm (ceil a b H - k), tsub_add_tsub_cancel hG hk]
  exact low

theorem Counts.mono (ct : Counts T H c) (cr : Counts R H d) (sub : ∀ x, R x → T x)
    (hx : 0 < x) (le : ht x ≤ H) : get d x ≤ get c x := by
  have h : All (ht x) (fun y => get d y ≤ get c y) := by
    refine back (H := H) (fun j => All j (fun y => get d y ≤ get c y))
      (by unfold All At; internal) ?_ _ le
    intro n hn ih y _ hy
    rcases hn.eq_or_lt with eq|lt
    · have ey := hy.eq.trans eq
      by_cases ry : R y
      · rw [cr.tip _ hy.pos ey ry,ct.tip _ hy.pos ey (sub y ry)]
      rw [cr.off _ hy.pos ey.le ry]
      exact zero_le
    rw [ct.add _ hy.pos (hy.eq.trans_lt lt), cr.add _ hy.pos (hy.eq.trans_lt lt)]
    exact add_le_add (hy.l.use (ih lt)) (hy.r.use (ih lt))
  exact h x ((ht_iff hx).mp rfl).2 ⟨hx,rfl⟩

theorem Counts.loss (ct : Counts T H c) (cr : Counts R H d) (sub : ∀ x, R x → T x)
    (hx : 0 < x) (le : ht x ≤ H) (miss : ¬ R x) : get c x + get d 1 ≤ get c 1 := by
  have law (y) (hy : 0 < y) (ly : ht y < H)
      (hyp : get c y + get d 1 ≤ get d y + get c 1) :
      get c (2*y) + get d 1 ≤ get d (2*y) + get c 1 ∧
      get c (2*y+1) + get d 1 ≤ get d (2*y+1) + get c 1 := by
    rw [ct.add _ hy ly, cr.add _ hy ly] at hyp
    have l := ct.mono cr sub (left_pos hy) (by rw [ht_left hy]; exact succ_le.mpr ly)
    have r := ct.mono cr sub (right_pos hy) (by rw [ht_right hy]; exact succ_le.mpr ly)
    constructor
    · rw [add_comm (get c (2*y)), add_assoc, add_comm (get d (2*y)), add_assoc] at hyp
      exact le_of_add_le_add_left ((add_le_add_left r _).trans hyp)
    · rw [add_assoc,add_assoc] at hyp
      exact le_of_add_le_add_left ((add_le_add_left l _).trans hyp)
  let Q (x : M) := 0 < x → ht x ≤ H → get c x + get d 1 ≤ get d x + get c 1
  have h (n : M) : ∀ y ≤ n, Q y := by
    refine ind (P := fun j => ∀ y ≤ j, Q y) (by unfold Q; internal) ?_ ?_ n
    · exact fun y hy h' => (h'.not_ge hy).elim
    intro m ih y hy pos ly
    rcases (show 1 ≤ y by simpa using succ_le.mpr pos).eq_or_lt with e|gt
    · rw [← e,add_comm]
    obtain ⟨z,hz,hchild⟩ := child_cases gt
    have ez : ht y = ht z + 1 := by
      rcases hchild with h|h
      · rw [h,ht_left hz]
      rw [h,ht_right hz]
    have lt := succ_le.mp (ez.symm.trans_le ly)
    have lt' : z < y := by
      rcases hchild with h|h
      · rw [h]; exact before_left hz
      rw [h]; exact before_right hz
    have h0 := law z hz lt (ih z (lt_succ.mp (lt'.trans_le hy)) hz lt.le)
    rcases hchild with h|h
    · rw [h]; exact h0.1
    rw [h]; exact h0.2
  have hh := h x x le_rfl hx le
  rwa [cr.off x hx le miss,zero_add] at hh

end Positive_Trees.RCA.Reverse
