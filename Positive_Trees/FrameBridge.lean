module

public import Positive_Trees.Forcing
public import Positive_Trees.Packet

@[expose] public section

namespace Positive_Trees.Packet

open Forcing

inductive Program (O : Tapes) where
  | zero
  | succ
  | left
  | right
  | old (g : O)
  | fresh
  | pair (f h : Program O)
  | comp (f h : Program O)
  | prec (f h : Program O)
  | rfind (f : Program O)

namespace Program

variable {O : Tapes}

def run (G : RealCode) : Program O → PF
  | .zero => fun _ => 0
  | .succ => fun n => Part.some (Nat.succ n)
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .old g => g.val
  | .fresh => tape G
  | .pair f h => fun n => Nat.pair <$> run G f n <*> run G h n
  | .comp f h => fun n => run G h n >>= run G f
  | .prec f h => fun p =>
    let (a, n) := Nat.unpair p
    n.rec (run G f a) fun y v => do
      let i ← v
      run G h (Nat.pair a (Nat.pair y i))
  | .rfind f => fun a => Nat.rfind fun n => (fun m => m = 0) <$> run G f (Nat.pair a n)

theorem sound (G : RealCode) (e : Program O) :
    Nat.RecursiveIn (insert (tape G) O) (run G e) := by
  induction e with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | old g => exact .oracle g.val (Set.mem_insert_of_mem _ g.property)
  | fresh => exact .oracle _ (Set.mem_insert _ _)
  | pair _ _ i j => exact .pair i j
  | comp _ _ i j => exact .comp i j
  | prec _ _ i j => exact .prec i j
  | rfind _ i => exact .rfind i

theorem complete {G : RealCode} {f : PF} (h : Nat.RecursiveIn (insert (tape G) O) f) :
    ∃ e : Program O, run G e = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg =>
    rcases Set.mem_insert_iff.mp hg with rfl | h
    · exact ⟨.fresh, rfl⟩
    · exact ⟨.old ⟨g,h⟩, rfl⟩
  | pair _ _ i j =>
    obtain ⟨e, rfl⟩ := i
    obtain ⟨d, rfl⟩ := j
    exact ⟨.pair e d, rfl⟩
  | comp _ _ i j =>
    obtain ⟨e, rfl⟩ := i
    obtain ⟨d, rfl⟩ := j
    exact ⟨.comp e d, rfl⟩
  | prec _ _ i j =>
    obtain ⟨e, rfl⟩ := i
    obtain ⟨d, rfl⟩ := j
    exact ⟨.prec e d, rfl⟩
  | rfind _ i =>
    obtain ⟨e, rfl⟩ := i
    exact ⟨.rfind e, rfl⟩

private def code (tag : O → ℕ) : Program O → ℕ
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .old g => Nat.pair 4 (tag g)
  | .fresh => Nat.pair 5 0
  | .pair f h => Nat.pair 6 (Nat.pair (code tag f) (code tag h))
  | .comp f h => Nat.pair 7 (Nat.pair (code tag f) (code tag h))
  | .prec f h => Nat.pair 8 (Nat.pair (code tag f) (code tag h))
  | .rfind f => Nat.pair 9 (code tag f)

private theorem code_inj {tag : O → ℕ} (ht : Function.Injective tag) :
    Function.Injective (code tag) := by
  intro e
  induction e <;> intro f <;> cases f <;> simp [code, Nat.pair_eq_pair]
  all_goals solve | intro h; exact ht h | grind

theorem listing (ho : O.Countable) :
    ∃ f : ℕ → Program O, Function.Surjective f := by
  let _ : Countable O := ho.to_subtype
  obtain ⟨tag, ht⟩ := Countable.exists_injective_nat O
  let _ : Countable (Program O) := ⟨⟨code tag, code_inj ht⟩⟩
  let _ : Nonempty (Program O) := ⟨.zero⟩
  exact exists_surjective_nat _

def verifies (e : Program O) (G : RealCode) (E : Family) : Prop :=
  ∀ a : Small.Trace, uniform a →
    (E (region a) ↔ ∃ i : ℕ, 1 ∈ run G e (Encodable.encode (a,i)))

def bad (S : Tree) (d : ℕ) (e : Program O) (G : RealCode) : Prop :=
  ∃ E, e.verifies G E ∧ upward E ∧ safe E S ∧ passes E (d+1)

theorem invariant_iff (S : Tree) (d : ℕ) (O : Tapes) (G : RealCode) :
    invariant S (d+1) (insert (tape G) O) ↔ ∀ e : Program O, ¬ bad S d e G := by
  constructor
  · rintro h e ⟨E, hv, hu, hs, hp⟩
    exact h E hu ⟨_, sound G e, hv⟩ hs hp
  · rintro h E hu ⟨f, hf, hv⟩ hs hp
    obtain ⟨e, rfl⟩ := complete hf
    exact h e ⟨E, hv, hu, hs, hp⟩

end Program

variable {P : Type*} [Preorder P] {F : Frame P} {p : P} {T S : Tree} {d : ℕ} {O : Tapes}

def Answers (F : Frame P) (p : P) (T : Tree) : Prop :=
  ∀ G, F.complete p G → ∃ Y l, Scheduled T G Y l

def Blocks (F : Frame P) (p : P) (S : Tree) (d : ℕ) (O : Tapes) : Prop :=
  ∀ e : Program O, ∃ φ : Formula,
    (∀ G, F.complete p G → (φ.Holds G ↔ Program.bad S d e G)) ∧
    (∀ q, q ≤ p → ¬ F.Forces φ q)

theorem preserve_many (ha : Answers F p T)
    (targets : ℕ → Tree) (depths : ℕ → ℕ) (oracles : ℕ → Tapes)
    (ho : ∀ i, (oracles i).Countable)
    (hb : ∀ i, Blocks F p (targets i) (depths i) (oracles i)) :
    ∃ G, F.complete p G ∧ ArraySolution T G ∧
      ∀ i, invariant (targets i) (depths i + 1) (insert (tape G) (oracles i)) := by
  let list (i : ℕ) := Classical.choose (Program.listing (ho i))
  have surj (i : ℕ) : Function.Surjective (list i) :=
    Classical.choose_spec (Program.listing (ho i))
  let φ (i j : ℕ) := Classical.choose (hb i (list i j))
  have spec (i j : ℕ) :
      (∀ G, F.complete p G →
        ((φ i j).Holds G ↔ Program.bad (targets i) (depths i) (list i j) G)) ∧
      (∀ q, q ≤ p → ¬ F.Forces (φ i j) q) :=
    Classical.choose_spec (hb i (list i j))
  let Γ (n : ℕ) := φ n.unpair.1 n.unpair.2
  obtain ⟨G, hg, hn⟩ := F.avoid p Γ (fun n => (spec n.unpair.1 n.unpair.2).2)
  obtain ⟨_, _, hs⟩ := ha G hg
  refine ⟨G, hg, hs.solution, ?_⟩
  intro i
  apply (Program.invariant_iff _ _ _ _).mpr
  intro e he
  obtain ⟨j, rfl⟩ := surj i e
  apply hn (Nat.pair i j)
  simpa only [Γ, Nat.unpair_pair] using ((spec i j).1 G hg).mpr he

theorem preserve_one (ha : Answers F p T) (ho : O.Countable) (hb : Blocks F p S d O) :
    ∃ G, ArraySolution T G ∧ invariant S (d+1) (insert (tape G) O) := by
  obtain ⟨G, _, hs, hi⟩ := preserve_many ha (fun _ => S) (fun _ => d)
    (fun _ => O) (fun _ => ho) (fun _ => hb)
  exact ⟨G, hs, hi 0⟩

/-- This forcing criterion requires scheduled paths but allows any formula
expressing each program's obstruction on the possible completions. -/
def ForcingHypothesis (S : Tree) : Prop :=
  ∀ d O, O.Finite → RealTapes O → invariant S d O → ∀ T, Closed T → Positive T →
    ∃ (P : Type) (ord : Preorder P) (F : @Frame P ord) (p : P),
      @Answers P ord F p T ∧ @Blocks P ord F p S d O

theorem extension_of_forcing (h : ForcingHypothesis S) : Extension S := by
  intro d O ho hr hi T hc hp
  obtain ⟨P, ord, F, p, ha, hb⟩ := h d O ho hr hi T hc hp
  exact @preserve_one P ord F p T S d O ha ho.countable hb

end Positive_Trees.Packet
