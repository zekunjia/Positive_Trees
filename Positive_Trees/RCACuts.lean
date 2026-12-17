module

public import Positive_Trees.RCASlackScale
import all Positive_Trees.RCAFiniteFlow

@[expose] public section

namespace Positive_Trees.RCA

section
variable {M : Type} [Arithmetic M]

/-- Start at the root if present. At each visited node stop or visit every child
in T, stopping by height H. A records the visited nodes and C the cut. -/
def Cut (T : M → Prop) (H : M) (A C : M → Prop) : Prop :=
  (A 1 ↔ T 1) ∧ ∀ x, 0 < x → ht x ≤ H →
    (A x → T x) ∧ (C x → A x) ∧ (A x → ¬ C x → ht x < H) ∧
    (ht x < H → (A (2*x) ↔ T (2*x) ∧ A x ∧ ¬ C x) ∧
      (A (2*x+1) ↔ T (2*x+1) ∧ A x ∧ ¬ C x))

/-- Sum the scaled weights at the stopping nodes, assigning zero to unvisited cones. -/
def CutCost (A C : M → Prop) (a b k H d : M) : Prop :=
  ∀ x, 0 < x → ht x ≤ H →
    (¬ A x → get d x = 0) ∧ (C x → get d x = E (grid k H - ceil a b (ht x))) ∧
    (A x → ¬ C x → get d x = get d (2*x) + get d (2*x+1))

end

variable {M : Type} [Model M] {T A C : M → Prop} {a b k H : M}

/-- Every internal cut at every height has scaled cost at least the prescribed bound. -/
def CutBound (T : M → Prop) (a b k : M) : Prop :=
  ∀ H A C, D A → D C → Cut T H A C → ∀ d, CutCost A C a b k H d →
    E (grid k H - k) ≤ get d 1

theorem Cut.cost (cut : Cut T H A C) (da : D A) (dc : D C) (a b k : M) :
    ∃ d, CutCost A C a b k H d := by
  classical
  let step (x z : M) := if A x then
    if C x then E (grid k H - ceil a b (ht x)) else get z (2*x) + get z (2*x+1)
    else 0
  obtain ⟨d,hd⟩ := descend (E (H+1)) step (by
    intro g h hg hh
    unfold step grid
    internal)
  refine ⟨d,fun x hx hn => ?_⟩
  obtain ⟨z,hz,hprev⟩ := hd x (node_bound hx hn)
  obtain ⟨_,hca,hnc,_⟩ := cut.2 x hx hn
  unfold step at hz
  rw [hz]
  refine ⟨fun no => by rw [ite_eq_right no], fun yes => ?_, fun ha no => ?_⟩
  · rw [ite_eq_left (hca yes), ite_eq_left yes]
  · have lt := hnc ha no
    rw [ite_eq_left ha, ite_eq_right no, hprev _ (before_left hx) (left_bound hx lt),
      hprev _ (before_right hx) (right_bound hx lt)]

theorem certificate_of_cut (dt : D T) (tr : Tree T) (da : D A) (cut : Cut T H A C)
    {d : M} (cost : CutCost A C a b k H d) :
    ∃ v, Certificate T a b k H v ∧ get v 1 ≤ get d 1 := by
  classical
  let score (x : M) := if A x then get d x else
    if T x then E (grid k H - ceil a b (ht x)) else 0
  obtain ⟨v,hv⟩ := tab (f := score) (by unfold score grid; internal) (E (H+1)+1)
  have lookup (x : M) (hx : x ≤ E (H+1)) : get v x = score x :=
    hv x (lt_succ.mpr hx)
  have root : get v 1 ≤ get d 1 := by
    rw [lookup _ (node_bound zero_lt_one (by rw [ht_one]; exact zero_le))]
    unfold score
    by_cases yes : T 1
    · rw [ite_eq_left (cut.1.mpr yes)]
    · rw [ite_eq_right (mt cut.1.mp yes), ite_eq_right yes]
      exact zero_le
  refine ⟨v, ?_, root⟩
  intro x tx hn
  have hx := tr.1 x tx
  rw [lookup x (node_bound hx hn)]
  unfold score
  by_cases active : A x
  · rw [ite_eq_left active]
    by_cases paid : C x
    · exact Or.inl ((cost x hx hn).2.1 paid).ge
    · have lt := (cut.2 x hx hn).2.2.1 active paid
      have child (y : M) (hy : y ≤ E (H+1)) (hey : A y ↔ T y ∧ A x ∧ ¬ C x) :
          get v y ≤ get d y := by
        rw [lookup y hy]
        unfold score
        by_cases hty : T y
        · rw [ite_eq_left (hey.mpr ⟨hty,active,paid⟩)]
        · rw [ite_eq_right (fun h => hty (hey.mp h).1), ite_eq_right hty]
          exact zero_le
      obtain ⟨hl,hr⟩ := (cut.2 x hx hn).2.2.2 lt
      refine Or.inr ⟨lt, ?_⟩
      rw [(cost x hx hn).2.2 active paid]
      exact add_le_add (child _ (left_bound hx lt) hl) (child _ (right_bound hx lt) hr)
  · rw [ite_eq_right active, ite_eq_left tx]
    exact Or.inl le_rfl

private theorem from_cut (dt : D T) (tr : Tree T) (hb : Bound T a b k) : CutBound T a b k := by
  intro H A C da _ cut d cost
  obtain ⟨v,hv,le⟩ := certificate_of_cut dt tr da cut cost
  exact (hb H v hv).trans le

private theorem choose_cut (dt : D T) (a b k H c : M)
    (hc : ∀ x, T x → ht x ≤ H →
      E (grid k H - ceil a b (ht x)) ≤ get c x ∨
      (ht x < H ∧ get c (2*x) + get c (2*x+1) ≤ get c x)) :
    ∃ A C, D A ∧ D C ∧ Cut T H A C ∧
      ∀ x, C x ↔ A x ∧ E (grid k H - ceil a b (ht x)) ≤ get c x := by
  classical
  let paid (x : M) := E (grid k H - ceil a b (ht x)) ≤ get c x
  let mark (x z : M) := if x = 1 then (1 : M) else
    if T (x/2) ∧ get z (x/2) = 1 ∧ ¬ paid (x/2) then 1 else 0
  obtain ⟨u,hu⟩ := ascend (E (H+1)) mark (by
    intro g h hg hh
    unfold mark paid grid
    internal)
  let A (x : M) := T x ∧ get u x = 1
  let C (x : M) := A x ∧ paid x
  refine ⟨A,C,by unfold A; internal, by unfold C A paid grid; internal,?_,fun _ => Iff.rfl⟩
  constructor
  · obtain ⟨z,hz,_⟩ := hu 1 (node_bound zero_lt_one (by rw [ht_one]; exact zero_le))
    exact ⟨fun h => h.1, fun ht1 => ⟨ht1, by rw [hz]; simp [mark]⟩⟩
  intro x hx hn
  refine ⟨fun h => h.1, fun h => h.1, ?_, ?_⟩
  · intro yes no
    exact ((hc x yes.1 hn).resolve_left (fun h => no ⟨yes,h⟩)).1
  intro lt
  have child (y : M) (hy : x < y) (hB : y ≤ E (H+1)) (he : y = 2*x ∨ y = 2*x+1) :
      A y ↔ T y ∧ A x ∧ ¬ C x := by
    obtain ⟨z,hz,hprev⟩ := hu y hB
    have hx1 : 1 ≤ x := by simpa using (succ_le.mpr hx)
    have ne := (hx1.trans_lt hy).ne'
    unfold mark at hz
    rw [ite_eq_right ne, half_eq he, hprev x hy] at hz
    unfold A
    rw [hz]
    by_cases h : T x ∧ get u x = 1 ∧ ¬ paid x
    · rw [ite_eq_left h]
      exact ⟨fun hy => ⟨hy.1,⟨h.1,h.2.1⟩,fun hc' => h.2.2 hc'.2⟩,
        fun hy => ⟨hy.1,rfl⟩⟩
    · rw [ite_eq_right h]
      refine ⟨fun hy => (zero_ne_one hy.2).elim, ?_⟩
      intro yes
      exact (h ⟨yes.2.1.1,yes.2.1.2,fun p => yes.2.2 ⟨yes.2.1,p⟩⟩).elim
  exact ⟨child _ (before_left hx) (left_bound hx lt) (.inl rfl),
    child _ (before_right hx) (right_bound hx lt) (.inr rfl)⟩

/-- Testing all local upper bounds is equivalent to testing the exact costs
of the internal prefix-free cuts. -/
theorem bound_iff_cutBound (dt : D T) (tr : Tree T) :
    Bound T a b k ↔ CutBound T a b k := by
  refine ⟨from_cut dt tr, ?_⟩
  intro hb H c hc
  obtain ⟨A,C,da,dc,cut,paid⟩ := choose_cut dt a b k H c hc
  obtain ⟨d,cost⟩ := cut.cost da dc a b k
  have step (x : M) (hx : 0 < x) (hn : ht x ≤ H)
      (prev : ht x < H → get d (2*x) ≤ get c (2*x) ∧ get d (2*x+1) ≤ get c (2*x+1)) :
      get d x ≤ get c x := by
    obtain ⟨hz,hp,hs⟩ := cost x hx hn
    by_cases active : A x
    · by_cases yes : C x
      · rw [hp yes]
        exact ((paid x).mp yes).2
      · rw [hs active yes]
        have tx := (cut.2 x hx hn).1 active
        obtain ⟨lt,le⟩ := (hc x tx hn).resolve_left (fun h => yes ((paid x).mpr ⟨active,h⟩))
        exact (add_le_add (prev lt).1 (prev lt).2).trans le
    · rw [hz active]
      exact zero_le
  have valid (j : M) : ∀ x ≤ E (H+1), 0 < x → ht x + j = H → get d x ≤ get c x := by
    refine ind (P := fun i => ∀ x ≤ E (H+1), 0 < x → ht x + i = H → get d x ≤ get c x)
      (by internal) ?_ ?_ j
    · intro x _ hx hn
      rw [add_zero] at hn
      exact step _ hx hn.le (fun lt => (hn.not_lt lt).elim)
    · intro i ih x _ hx hn
      refine step x hx (hn ▸ le_self_add) (fun lt => ⟨?_,?_⟩)
      · apply ih _ (left_bound hx lt) (left_pos hx)
        rw [ht_left hx, add_assoc, add_comm 1 i, hn]
      · apply ih _ (right_bound hx lt) (right_pos hx)
        rw [ht_right hx, add_assoc, add_comm 1 i, hn]
  have hh : 1 ≤ E (H+1) := by simpa using (succ_le.mpr (E_pos (H+1)))
  exact (hb H A C da dc cut d cost).trans (valid H 1 hh zero_lt_one (by simp))

end Positive_Trees.RCA
