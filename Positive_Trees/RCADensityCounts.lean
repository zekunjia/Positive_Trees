module

public import Positive_Trees.RCAComprehension
public import Positive_Trees.RCAReverseCount

@[expose] public section

namespace Positive_Trees.RCA.Density

open Reverse

section
variable {M : Type} [Arithmetic M]

/-- Level densities are bounded below by a positive reciprocal. -/
def Positive (T : M → Prop) : Prop :=
  ∃ k, ∀ H c, Counts T H c → E H ≤ k * get c 1

/-- At every later level the missing fraction above the word x is at most a/b.
Counts are finite tables, not limits or measures in an ambient real field. -/
def Good (T : M → Prop) (a b x : M) : Prop :=
  0 < x ∧ ∀ H c, ht x ≤ H → Counts T H c →
    b * E (H - ht x) ≤ b * get c x + a * E (H - ht x)

end

variable {M : Type} [Model M] {T : M → Prop} {H n c x : M}

/-- Local conservation lets a comparison at the leaves propagate up the tree. -/
structure Mass (H : M) (f : M → M) : Prop where
  code : F f
  split : ∀ n < H, ∀ x, At n x → f x = f (2*x) + f (2*x+1)

namespace Mass
variable {f g : M → M}

theorem compare (hf : Mass H f) (hg : Mass H g) (tip : ∀ x, At H x → f x ≤ g x)
    (hn : n ≤ H) (hx : At n x) : f x ≤ g x := by
  have df := hf.code
  have dg := hg.code
  refine hx.use (back (H := H) (fun i => All i (fun y => f y ≤ g y))
    (by unfold All At; internal) ?_ _ hn)
  intro i hi ih y _ hy
  rcases hi.eq_or_lt with eq|lt
  · exact tip y (eq ▸ hy)
  rw [hf.split i lt y hy, hg.split i lt y hy]
  exact add_le_add (hy.l.use (ih lt)) (hy.r.use (ih lt))

theorem sum (hf : Mass H f) (hg : Mass H g) : Mass H (fun y => f y + g y) := by
  refine ⟨Model.c_add hf.code hg.code, ?_⟩
  intro i hi y hy
  rw [hf.split i hi y hy, hg.split i hi y hy, add_add_add_comm]

theorem scale (hf : Mass H f) (a : M) : Mass H (fun y => a * f y) := by
  refine ⟨Model.c_mul (Model.c_const a) hf.code, ?_⟩
  intro i hi y hy
  rw [hf.split i hi y hy, mul_add]

theorem count (ct : Counts T H c) (hn : n ≤ H) : Mass n (get c) :=
  ⟨by internal, fun _ lt _ hy => ct.add _ hy.pos (hy.eq.trans_lt (lt.trans_le hn))⟩

theorem step (lt : n < H) : H - n = H - (n+1) + 1 := by
  rw [tsub_add_eq_add_tsub (succ_le.mpr lt), add_tsub_add_eq_tsub_right]

theorem capacity (hn : n ≤ H) : Mass n (fun y => E (H - ht y)) := by
  refine ⟨by internal, ?_⟩
  intro i hi y hy
  rw [hy.eq, hy.l.eq, hy.r.eq, step (hi.trans_le hn), E_succ, two_mul]

theorem upper (ct : Counts T H c) (hn : n ≤ H) (hx : At n x) :
    get c x ≤ E (H - n) := by
  rw [← hx.eq]
  refine (count ct le_rfl).compare (capacity le_rfl) ?_ hn hx
  intro y hy
  by_cases h : T y
  · rw [ct.tip _ hy.pos hy.eq h, hy.eq, tsub_self, E_zero]
  rw [ct.off _ hy.pos hy.eq.le h]
  exact zero_le

theorem refine_count {d : M} (ch : Counts T H c) (cn : Counts T n d) (hn : n ≤ H)
    {i : M} (hi : i ≤ n) (hx : At i x) : get c x ≤ E (H - n) * get d x := by
  refine (count ch hn).compare ((count cn le_rfl).scale _) ?_ hi hx
  intro y hy
  by_cases h : T y
  · rw [cn.tip _ hy.pos hy.eq h, mul_one]
    exact upper ch hn hy
  rw [ch.off _ hy.pos (hy.eq.trans_le hn) h]
  exact zero_le

end Mass

theorem rel_code {R : M → M → Prop} {u v : M → M}
    (dr : D (fun z => R (p₁ z) (p₂ z))) (hu : F u) (hv : F v) :
    D (fun z => R (u z) (v z)) := by
  simpa using Model.c_mem dr (Model.c_pair hu hv)

/-- The graph of the finite count-table test is internally decidable,
uniformly in any coded family of trees. -/
theorem family_code {R : M → M → Prop} {w u v : M → M}
    (dr : D (fun z => R (p₁ z) (p₂ z))) (hw : F w) (hu : F u) (hv : F v) :
    D (fun z => Counts (R (w z)) (u z) (v z)) := by
  let Q (T : M → Prop) (H c : M) := ∀ x < E (H+1), 0 < x → ht x ≤ H →
    (¬ T x → get c x = 0) ∧ (ht x = H → T x → get c x = 1) ∧
    (ht x < H → get c x = get c (2*x) + get c (2*x+1))
  have eq (T : M → Prop) (H c : M) : Counts T H c ↔ Q T H c := by
    constructor
    · exact fun ct x _ hx le => ⟨ct.off x hx le, ct.tip x hx, ct.add x hx⟩
    intro h
    have test (x) (hx : 0 < x) (le : ht x ≤ H) :=
      h x (((ht_iff hx).mp rfl).2.trans_le (E_mono.monotone (add_le_add_left le _))) hx le
    exact ⟨fun x hx le => (test x hx le).1,
      fun x hx e => (test x hx e.le).2.1 e, fun x hx lt => (test x hx lt.le).2.2 lt⟩
  simp_rw [eq]
  unfold Q
  have q : D (fun z => R (w (p₁ z)) (p₂ z)) := rel_code dr (by internal) (by internal)
  internal

theorem counts_code {u v : M → M} (dt : D T) (hu : F u) (hv : F v) :
    D (fun z => Counts T (u z) (v z)) :=
  family_code (R := fun _ => T) (by internal) Model.c_id hu hv

theorem count_function (dt : D T) (tr : Tree T) :
    ∃ u, F u ∧ ∀ H, Counts T H (u H) := by
  obtain ⟨u, du, ok, _⟩ := leastF (P := Counts T)
    (counts_code dt (by internal) (by internal)) (counts dt tr)
  exact ⟨u,du,ok⟩

end Positive_Trees.RCA.Density
