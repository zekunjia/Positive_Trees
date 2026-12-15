module

public import Positive_Trees.Basic

@[expose] public section

namespace Positive_Trees.Forcing

inductive Formula where
  | atom (U : Word → Prop)
  | conj (f : ℕ → Formula)
  | disj (f : ℕ → Formula)
  | neg (φ : Formula)

def Formula.Holds : Formula → RealCode → Prop
  | .atom U, x => ∃ n, U (seg x n)
  | .conj f, x => ∀ i, (f i).Holds x
  | .disj f, x => ∃ i, (f i).Holds x
  | .neg φ, x => ¬ φ.Holds x

theorem Formula.atom_of_open (V : RealCode → Prop)
    (ho : ∀ x, V x → ∃ n, ∀ y, seg y n = seg x n → V y) :
    ∃ U, ∀ x, (atom U).Holds x ↔ V x := by
  refine ⟨fun σ => ∀ y, seg y σ.length = σ → V y, ?_⟩
  intro x
  rw [Holds]
  simp only [seg_length]
  exact ⟨fun ⟨_, h⟩ => h x rfl, ho x⟩

structure Frame (P : Type*) [Preorder P] where
  complete : P → RealCode → Prop
  nonempty : ∀ p, ∃ x, complete p x
  nested : ∀ {q p}, q ≤ p → ∀ {x}, complete q x → complete p x
  closed : ∀ p x, (∀ n, ∃ y, complete p y ∧ seg y n = seg x n) → complete p x
  fixes : ∀ p n, ∃ q, q ≤ p ∧
    ∀ x y, complete q x → complete q y → seg x n = seg y n

variable {P : Type*} [Preorder P]

def DenseBelow (A : P → Prop) (p : P) : Prop :=
  ∀ q, q ≤ p → ∃ r, r ≤ q ∧ A r

variable {A B : P → Prop} {p q : P}

private theorem DenseBelow.restrict (h : DenseBelow A p) (hq : q ≤ p) : DenseBelow A q :=
  fun r hr => h r (hr.trans hq)

private theorem DenseBelow.map (h : DenseBelow A p) (f : ∀ r, A r → B r) :
    DenseBelow B p := by
  intro r hr
  obtain ⟨s, hs, ha⟩ := h r hr
  exact ⟨s, hs, f s ha⟩

private theorem DenseBelow.flatten (h : DenseBelow (DenseBelow A) p) : DenseBelow A p := by
  intro r hr
  obtain ⟨s, hs, hd⟩ := h r hr
  obtain ⟨t, ht, ha⟩ := hd s le_rfl
  exact ⟨t, ht.trans hs, ha⟩

namespace Frame

variable (S : Frame P)

def Forces : Formula → P → Prop
  | .atom U, p => DenseBelow (fun q => ∀ x, S.complete q x → (Formula.atom U).Holds x) p
  | .conj f, p => ∀ i, Forces (f i) p
  | .disj f, p => DenseBelow (fun q => ∃ i, Forces (f i) q) p
  | .neg φ, p => ∀ q, q ≤ p → ¬ Forces φ q

theorem persistent (φ : Formula) (hq : q ≤ p) (h : S.Forces φ p) : S.Forces φ q := by
  induction φ with
  | atom U => exact DenseBelow.restrict h hq
  | conj f ih => exact fun i => ih i (h i)
  | disj f => exact DenseBelow.restrict h hq
  | neg φ => exact fun r hr => h r (hr.trans hq)

theorem regular (φ : Formula) (h : DenseBelow (S.Forces φ) p) : S.Forces φ p := by
  induction φ with
  | atom U => exact DenseBelow.flatten h
  | conj f ih => exact fun i => ih i (h.map fun _ hf => hf i)
  | disj f => exact DenseBelow.flatten h
  | neg φ =>
    intro q hq hf
    obtain ⟨r, hr, hn⟩ := h q hq
    exact hn r le_rfl (S.persistent φ hr hf)

theorem refine_neg (φ : Formula) (h : ¬ S.Forces φ p) :
    ∃ q, q ≤ p ∧ S.Forces (.neg φ) q := by
  by_contra! hn
  apply h
  apply S.regular
  intro q hq
  by_contra! he
  exact hn q hq he

def Resolved : Formula → P → Prop
  | .atom U, p => (∀ x, S.complete p x → (Formula.atom U).Holds x) ∨
      S.Forces (.neg (.atom U)) p
  | .conj f, p => S.Forces (.conj f) p ∨ ∃ i, S.Forces (.neg (f i)) p
  | .disj f, p => (∃ i, S.Forces (f i) p) ∨ S.Forces (.neg (.disj f)) p
  | .neg φ, p => S.Forces φ p ∨ S.Forces (.neg φ) p

theorem resolve (φ : Formula) (p : P) : ∃ q, q ≤ p ∧ S.Resolved φ q := by
  cases φ with
  | atom U =>
    by_cases h : S.Forces (.atom U) p
    · obtain ⟨q, hq, cert⟩ := h p le_rfl
      exact ⟨q, hq, Or.inl cert⟩
    · obtain ⟨q, hq, hn⟩ := S.refine_neg _ h
      exact ⟨q, hq, Or.inr hn⟩
  | conj f =>
    by_cases h : S.Forces (.conj f) p
    · exact ⟨p, le_rfl, Or.inl h⟩
    · rw [Forces] at h
      obtain ⟨i, hi⟩ := not_forall.mp h
      obtain ⟨q, hq, hn⟩ := S.refine_neg _ hi
      exact ⟨q, hq, Or.inr ⟨i, hn⟩⟩
  | disj f =>
    by_cases h : S.Forces (.disj f) p
    · obtain ⟨q, hq, cert⟩ := h p le_rfl
      exact ⟨q, hq, Or.inl cert⟩
    · obtain ⟨q, hq, hn⟩ := S.refine_neg _ h
      exact ⟨q, hq, Or.inr hn⟩
  | neg φ =>
    by_cases h : S.Forces φ p
    · exact ⟨p, le_rfl, Or.inl h⟩
    · obtain ⟨q, hq, hn⟩ := S.refine_neg _ h
      exact ⟨q, hq, Or.inr hn⟩

end Frame

namespace Formula

def child : Formula → ℕ → Formula
  | .atom U, _ => .atom U
  | .conj f, i => f i
  | .disj f, i => f i
  | .neg φ, _ => φ

def node (φ : Formula) (s : List ℕ) : Formula := s.foldl child φ

def task (Γ : ℕ → Formula) (n : ℕ) : Formula :=
  let a := (Encodable.decode (α := ℕ × List ℕ) n.unpair.1).getD (0, [])
  (Γ a.1).node a.2

theorem scheduled (Γ : ℕ → Formula) (i : ℕ) (s : List ℕ) (b : ℕ) :
    ∃ n ≥ b, task Γ n = (Γ i).node s := by
  refine ⟨Nat.pair (Encodable.encode (i, s)) b, ?_, ?_⟩
  · exact Nat.right_le_pair _ _
  · simp [task]

end Formula

namespace Frame

variable (S : Frame P) {c : ℕ → P} {G : RealCode}

def Shrinking (c : ℕ → P) : Prop :=
  ∀ n x y, S.complete (c (n+1)) x → S.complete (c (n+1)) y → seg x n = seg y n

private theorem build (p : P) (Γ : ℕ → Formula) (D : ℕ → P → Prop)
    (hd : ∀ n q, ∃ r, r ≤ q ∧ ∀ t, t ≤ r → D n t) :
    ∃ c : ℕ → P, c 0 = p ∧ Antitone c ∧ S.Shrinking c ∧
      (∀ n, D n (c (n+1))) ∧ (∀ n, S.Resolved (Formula.task Γ n) (c (n+1))) := by
  have step (n : ℕ) (q : P) : ∃ t, t ≤ q ∧ D n t ∧ S.Resolved (Formula.task Γ n) t ∧
      ∀ x y, S.complete t x → S.complete t y → seg x n = seg y n := by
    obtain ⟨r, hr, hD⟩ := hd n q
    obtain ⟨u, hu, hfix⟩ := S.fixes r n
    obtain ⟨t, ht, hres⟩ := S.resolve (Formula.task Γ n) u
    exact ⟨t, (ht.trans hu).trans hr, hD t (ht.trans hu), hres,
      fun x y hx hy => hfix x y (S.nested ht hx) (S.nested ht hy)⟩
  let c : ℕ → P := Nat.rec p (fun n q => Classical.choose (step n q))
  have spec (n : ℕ) : c (n+1) ≤ c n ∧ D n (c (n+1)) ∧
      S.Resolved (Formula.task Γ n) (c (n+1)) ∧
      ∀ x y, S.complete (c (n+1)) x → S.complete (c (n+1)) y → seg x n = seg y n :=
    Classical.choose_spec (step n (c n))
  refine ⟨c, rfl, ?_, fun n => (spec n).2.2.2, fun n => (spec n).2.1,
    fun n => (spec n).2.2.1⟩
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step h ih => exact (spec _).1.trans ih

private theorem agree {x y : RealCode} {n i : ℕ}
    (he : seg x n = seg y n) (hi : i < n) : x i = y i := by
  have h := congrArg (fun s : Word => s[i]?) he
  simpa [seg, hi] using h

theorem completion (hc : Antitone c) (hs : S.Shrinking c) :
    ∃! x, ∀ n, S.complete (c n) x := by
  let w (n : ℕ) := Classical.choose (S.nonempty (c n))
  have hw (n) : S.complete (c n) (w n) := Classical.choose_spec (S.nonempty _)
  let x : RealCode := fun i => w (i+2) i
  refine ⟨x, ?_, ?_⟩
  · intro n
    apply S.closed
    intro d
    let m := n + d + 1
    refine ⟨w m, S.nested (hc (show n ≤ m by unfold m; omega)) (hw _), ?_⟩
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < d := by simpa using hi
    have he := hs (i+1) _ _ (S.nested (hc (show i+2 ≤ m by unfold m; omega)) (hw m))
      (hw (i+2))
    simpa [seg, x] using agree he (Nat.lt_succ_self i)
  · intro y hy
    funext i
    change y i = w (i+2) i
    exact agree (hs (i+1) y (w (i+2)) (hy _) (hw (i+2))) (Nat.lt_succ_self i)

private theorem consistent (hc : Antitone c) {φ : Formula} {n : ℕ}
    (hf : ∃ i, S.Forces φ (c i)) (hn : S.Forces (.neg φ) (c n)) : False := by
  obtain ⟨i, hi⟩ := hf
  exact hn _ (hc (Nat.le_max_right i n)) (S.persistent φ (hc (Nat.le_max_left i n)) hi)

theorem truth_of_resolved (hc : Antitone c) (hs : S.Shrinking c)
    (hg : ∀ n, S.complete (c n) G) (φ : Formula)
    (hr : ∀ s, ∃ n, S.Resolved (φ.node s) (c n)) :
    φ.Holds G ↔ ∃ n, S.Forces φ (c n) := by
  induction φ with
  | atom U =>
    obtain ⟨n, hn⟩ := hr []
    change (∀ x, S.complete (c n) x → (Formula.atom U).Holds x) ∨
      S.Forces (.neg (.atom U)) (c n) at hn
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨d+1, ?_⟩
      intro q hq
      refine ⟨q, le_rfl, ?_⟩
      intro x hx
      exact ⟨d, (hs d G x (hg _) (S.nested hq hx)) ▸ hd⟩
    · intro hf
      exact (hn.resolve_right (S.consistent hc hf)) G (hg n)
  | conj f ih =>
    have hchild (i : ℕ) := ih i (fun s => hr (i :: s))
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hr []
      change S.Forces (.conj f) (c n) ∨ ∃ i, S.Forces (.neg (f i)) (c n) at hn
      rcases hn with hf | ⟨i, hi⟩
      · exact ⟨n, hf⟩
      · exact (S.consistent hc ((hchild i).mp (h i)) hi).elim
    · rintro ⟨n, hn⟩ i
      exact (hchild i).mpr ⟨n, hn i⟩
  | disj f ih =>
    have hchild (i : ℕ) := ih i (fun s => hr (i :: s))
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨n, hn⟩ := (hchild i).mp hi
      exact ⟨n, fun q hq => ⟨q, le_rfl, i, S.persistent _ hq hn⟩⟩
    · intro hf
      obtain ⟨n, hn⟩ := hr []
      change (∃ i, S.Forces (f i) (c n)) ∨ S.Forces (.neg (.disj f)) (c n) at hn
      obtain ⟨i, hi⟩ := hn.resolve_right (S.consistent hc hf)
      exact ⟨i, (hchild i).mpr ⟨n, hi⟩⟩
  | neg φ ih =>
    have hchild := ih (fun s => hr (0 :: s))
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hr []
      change S.Forces φ (c n) ∨ S.Forces (.neg φ) (c n) at hn
      exact ⟨n, hn.resolve_left (fun hp => h (hchild.mpr ⟨n, hp⟩))⟩
    · rintro ⟨n, hn⟩ h
      exact S.consistent hc (hchild.mp h) hn

theorem truth_with (p : P) (Γ : ℕ → Formula) (D : ℕ → P → Prop)
    (hd : ∀ n q, ∃ r, r ≤ q ∧ ∀ t, t ≤ r → D n t) :
    ∃ c : ℕ → P, ∃ G : RealCode, c 0 = p ∧ Antitone c ∧ S.Shrinking c ∧
      (∀ n, D n (c (n+1))) ∧ (∀ n, S.complete (c n) G) ∧
      (∀ x, (∀ n, S.complete (c n) x) → x = G) ∧
      ∀ i, (Γ i).Holds G ↔ ∃ n, S.Forces (Γ i) (c n) := by
  obtain ⟨c, h0, hc, hs, hD, hr⟩ := S.build p Γ D hd
  obtain ⟨G, hg, huniq⟩ := S.completion hc hs
  refine ⟨c, G, h0, hc, hs, hD, hg, huniq, ?_⟩
  intro i
  apply S.truth_of_resolved hc hs hg
  intro s
  obtain ⟨n, _, hn⟩ := Formula.scheduled Γ i s 0
  exact ⟨n+1, hn ▸ hr n⟩

/-- For any countable list of formulas, there is a descending sequence of conditions
with a unique common completion. Each listed formula holds there exactly when
some condition in the sequence forces it. -/
theorem truth (p : P) (Γ : ℕ → Formula) :
    ∃ c : ℕ → P, ∃ G : RealCode, c 0 = p ∧ Antitone c ∧
      (∀ n, S.complete (c n) G) ∧ (∀ x, (∀ n, S.complete (c n) x) → x = G) ∧
      ∀ i, (Γ i).Holds G ↔ ∃ n, S.Forces (Γ i) (c n) := by
  obtain ⟨c, G, h0, hc, _, _, hg, hu, ht⟩ :=
    S.truth_with p Γ (fun _ _ => True) (fun _ q => ⟨q, le_rfl, fun _ _ => trivial⟩)
  exact ⟨c, G, h0, hc, hg, hu, ht⟩

theorem avoid (p : P) (Γ : ℕ → Formula)
    (h : ∀ i q, q ≤ p → ¬ S.Forces (Γ i) q) :
    ∃ G, S.complete p G ∧ ∀ i, ¬ (Γ i).Holds G := by
  obtain ⟨c, G, h0, hc, hg, _, ht⟩ := S.truth p Γ
  refine ⟨G, h0 ▸ hg 0, ?_⟩
  intro i hi
  obtain ⟨n, hn⟩ := (ht i).mp hi
  exact h i (c n) (h0 ▸ hc (Nat.zero_le n)) hn

end Frame

end Positive_Trees.Forcing
