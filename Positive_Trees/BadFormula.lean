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

/-- If no stronger condition forces any of the specified obstructions, a sequence of
distinct paths can be adjoined while preserving the next depth of the invariant. -/
theorem extension_of_nonforcing {S : Tree} (h : Nonforcing S) : Extension S := by
  apply extension_of_forcing
  intro d O ho hr hi T hc hp
  obtain ⟨P,ord,F,p,ha,hb⟩ := h d O ho hr hi T hc hp
  exact ⟨P,ord,F,p,ha,fun e => ⟨Program.obstruction S d e,
    fun G _ => Program.obstruction_spec S d e G,hb e⟩⟩

end Positive_Trees.Packet
