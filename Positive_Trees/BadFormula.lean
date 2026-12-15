module

public import Positive_Trees.TestFormula
public import Positive_Trees.OpenProgram
public import Positive_Trees.Canonical

@[expose] public section

namespace Positive_Trees.Packet
open Forcing
namespace Program

variable {O : Tapes}

theorem reports_definable (e : Program O) (a : Small.Trace) :
    Definable (fun G => reports e G a) := by
  obtain ⟨U,hU⟩ := trace_atom e a
  exact ⟨.atom U,hU⟩

theorem canonical_definable (e : Program O) (V : Set RealCode) :
    Definable (fun G => canonical e G V) := by
  unfold canonical
  apply Definable.ex
  intro a
  exact (Definable.const _).and ((Definable.const _).and (reports_definable e a))

/-- A countable formula expresses that the program enumerates an upward family of clopen
sets meeting the path set of `S` and passing the tests at depth `d + 1`. -/
theorem bad_definable (S : Tree) (d : ℕ) (e : Program O) :
    Definable (fun G => bad S d e G) := by
  have hv : Definable (fun G => verifies e G (canonical e G)) := by
    unfold verifies
    apply Definable.all
    intro a
    exact (Definable.const _).imp ((canonical_definable e _).iff (reports_definable e a))
  have hs : Definable (fun G => safe (canonical e G) S) := by
    unfold safe
    apply Definable.all
    intro a
    exact (Definable.const _).imp ((canonical_definable e _).imp (.const _))
  exact (hv.and (hs.and (definable_passes (canonical_definable e) (d+1)))).of_iff
    (fun G => (bad_iff S d e G).symm)

noncomputable def obstruction (S : Tree) (d : ℕ) (e : Program O) : Formula :=
  (bad_definable S d e).choose

theorem obstruction_spec (S : Tree) (d : ℕ) (e : Program O) (G : RealCode) :
    (obstruction S d e).Holds G ↔ bad S d e G :=
  (bad_definable S d e).choose_spec G

end Program

def Nonforcing (S : Tree) : Prop :=
  ∀ d O, O.Finite → RealTapes O → invariant S d O → ∀ T, Closed T → Positive T →
    ∃ (P : Type) (ord : Preorder P) (F : @Frame P ord) (p : P),
      @Answers P ord F p T ∧
        ∀ e : Program O, ∀ q, @LE.le P ord.toLE q p →
          ¬ @Frame.Forces P ord F (Program.obstruction S d e) q

/-- Preservation by adjoining a single array with a convergence and departure schedule. -/
def ScheduledStep (S : Tree) : Prop :=
  ∀ d O, O.Finite → RealTapes O → invariant S d O → ∀ T, Closed T → Positive T →
    ∃ g y l, Scheduled T g y l ∧ invariant S (d+1) (insert (tape g) O)

/-- An unrestricted choice of frame is equivalent to scheduled preservation:
the reverse direction uses the same singleton completion at every condition. -/
theorem nonforcing_iff_scheduled {S : Tree} : Nonforcing S ↔ ScheduledStep S := by
  constructor
  · intro h d O ho hr hi T hc hp
    obtain ⟨P, ord, F, p, ha, hb⟩ := h d O ho hr hi T hc hp
    let _ : Preorder P := ord
    have blocks : Blocks F p S d O :=
      fun e => ⟨Program.obstruction S d e, fun G _ => Program.obstruction_spec S d e G, hb e⟩
    obtain ⟨g, hg, _, hnext⟩ := preserve_many ha (fun _ => S) (fun _ => d)
      (fun _ => O) (fun _ => ho.countable) (fun _ => blocks)
    obtain ⟨y, l, hs⟩ := ha g hg
    exact ⟨g, y, l, hs, hnext 0⟩
  · intro h d O ho hr hi T hc hp
    obtain ⟨g, y, l, hs, hnext⟩ := h d O ho hr hi T hc hp
    let F : Frame ℕ := {
      complete := fun _ x => x = g
      nonempty := fun _ => ⟨g, rfl⟩
      nested := by intro _ _ _ _ hx; exact hx
      closed := by
        intro _ x hlim
        funext i
        obtain ⟨w, hw, he⟩ := hlim (i+1)
        rw [hw] at he
        exact (seg_eq_iff.mp he i (Nat.lt_succ_self i)).symm
      fixes := by
        intro p n
        exact ⟨p, le_rfl, fun x z hx hz => congrArg (fun r => seg r n) (hx.trans hz.symm)⟩ }
    refine ⟨ℕ, inferInstance, F, 0, ?_, ?_⟩
    · intro x hx
      have eq : x = g := hx
      exact ⟨y, l, eq.symm ▸ hs⟩
    · intro e q _ hf
      obtain ⟨c, x, h0, _, hx, _, ht⟩ := F.truth q (fun _ => Program.obstruction S d e)
      have eq : x = g := hx 0
      have holds : (Program.obstruction S d e).Holds x := (ht 0).mpr ⟨0, h0.symm ▸ hf⟩
      exact (Program.invariant_iff S d O g).mp hnext e
        ((Program.obstruction_spec S d e g).mp (eq ▸ holds))

/-- If every completion of the starting condition is a scheduled answer and
no refinement forces an obstruction, adjoining an array preserves the next invariant. -/
theorem extension_of_nonforcing {S : Tree} (h : Nonforcing S) : Extension S := by
  intro d O ho hr hi T hc hp
  obtain ⟨g, _, _, hs, hnext⟩ := nonforcing_iff_scheduled.mp h d O ho hr hi T hc hp
  exact ⟨g, hs.solution, hnext⟩

end Positive_Trees.Packet
