module

public import Positive_Trees.FrameBridge

@[expose] public section

namespace Positive_Trees.Packet.Program

variable {O : Tapes} {α β : Type}

private def Stable (f : RealCode → Part α) : Prop :=
  ∀ b x, b ∈ f x → ∃ n, ∀ y, seg y n = seg x n → b ∈ f y

private theorem shorten {x y : RealCode} {m n : ℕ} (h : m ≤ n)
    (e : seg y n = seg x n) : seg y m = seg x m :=
  seg_ext fun i hi => seg_eq_iff.mp e i (hi.trans_le h)

private theorem Stable.const (v : Part α) : Stable (fun _ => v) :=
  fun _ _ h => ⟨0, fun _ _ => h⟩

private theorem Stable.map {f : RealCode → Part α} (hf : Stable f) (g : α → β) :
    Stable (fun x => g <$> f x) := by
  intro b x h
  obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff g).mp h
  obtain ⟨n, hn⟩ := hf a x ha
  exact ⟨n, fun y he => Part.mem_map g (hn y he)⟩

private theorem Stable.bind {f : RealCode → Part α} (hf : Stable f)
    {g : RealCode → α → Part β} (hg : ∀ a, Stable (fun x => g x a)) :
    Stable (fun x => f x >>= g x) := by
  intro b x h
  obtain ⟨a, ha, hb⟩ := Part.mem_bind_iff.mp h
  obtain ⟨n, hn⟩ := hf a x ha
  obtain ⟨m, hm⟩ := hg a b x hb
  refine ⟨max n m, fun y e => ?_⟩
  exact Part.mem_bind (hn y (shorten (Nat.le_max_left _ _) e))
    (hm y (shorten (Nat.le_max_right _ _) e))

private theorem Stable.rfind {p : RealCode → ℕ → Part Bool}
    (hp : ∀ i, Stable (fun x => p x i)) : Stable (fun x => Nat.rfind (p x)) := by
  intro b x hx
  obtain ⟨n, hn⟩ := hp b true x (Nat.rfind_spec hx)
  have prev (i : Fin b) := hp i false x (Nat.rfind_min hx i.isLt)
  choose cut hcut using prev
  refine ⟨max n (Finset.univ.sup cut), fun y e => Nat.mem_rfind.mpr ⟨?_, ?_⟩⟩
  · exact hn y (shorten (Nat.le_max_left _ _) e)
  · intro i hi
    have hle := Finset.le_sup (f := cut) (Finset.mem_univ (⟨i, hi⟩ : Fin b))
    exact hcut ⟨i, hi⟩ y (shorten (hle.trans (Nat.le_max_right _ _)) e)

private theorem stable_run (e : Program O) (a : ℕ) : Stable fun x => run x e a := by
  induction e generalizing a with
  | zero | succ | left | right | old => exact Stable.const _
  | fresh =>
    intro b x hb
    refine ⟨a+1, ?_⟩
    intro y he
    change b ∈ Part.some (y a).toNat
    rw [seg_eq_iff.mp he a (Nat.lt_succ_self a)]
    exact hb
  | pair f h ihf ihh =>
    exact ((ihf a).map Nat.pair).bind (g := fun x k => k <$> run x h a)
      (fun k => (ihh a).map k)
  | comp f h ihf ihh =>
    exact (ihh a).bind (g := fun x => run x f) ihf
  | prec f h ihf ihh =>
    simp only [run]
    cases a.unpair with
    | mk u n =>
      induction n with
      | zero => exact ihf u
      | succ n ih =>
        exact ih.bind (g := fun x i => run x h (Nat.pair u (Nat.pair n i)))
          (fun _ => ihh _)
  | rfind f ih =>
    exact Stable.rfind (p := fun x n => (fun m => decide (m = 0)) <$> run x f (Nat.pair a n))
      (fun n => (ih _).map _)

theorem run_open (e : Program O) (a b : ℕ) :
    ∀ x, b ∈ run x e a → ∃ n, ∀ y, seg y n = seg x n → b ∈ run y e a :=
  stable_run e a b

theorem trace_atom (e : Program O) (a : Small.Trace) :
    ∃ U, ∀ x, (Forcing.Formula.atom U).Holds x ↔
      ∃ i : ℕ, 1 ∈ run x e (Encodable.encode (a,i)) := by
  apply Forcing.Formula.atom_of_open
  rintro x ⟨i, hi⟩
  obtain ⟨n, hn⟩ := e.run_open _ _ x hi
  exact ⟨n, fun y he => ⟨i, hn y he⟩⟩

end Positive_Trees.Packet.Program
