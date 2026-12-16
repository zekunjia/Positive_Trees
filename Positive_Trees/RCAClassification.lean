module

public import Positive_Trees.RCABits
public import Positive_Trees.RCACompact
public import Positive_Trees.RCACuts
public import Positive_Trees.RCAFiniteFlow
public import Positive_Trees.RCAModel
public import Positive_Trees.RCAPadding
public import Positive_Trees.RCAPaths
public import Positive_Trees.RCAStandard
public import Positive_Trees.RCASupport
public import Positive_Trees.RCASupportCost

@[expose] public section

namespace Positive_Trees.RCA

variable {M : Type} [Arithmetic M] (S : Set (Set M))

def Coded (P : M → Prop) : Prop := {x | P x} ∈ S

/-- Weak König's lemma, with paths represented by sets of one-bits. -/
def WeakKonig : Prop :=
  ∀ T, Coded S T → Tree T → Infinite T → ∃ X, Coded S X ∧ BitPath T X

/-- Test the cost of every internally coded finite cut with exponent a/b at every height. -/
def CutTest (T : M → Prop) (a b k : M) : Prop :=
  ∀ H, ∀ A, Coded S A → ∀ C, Coded S C → Cut T H A C → ∀ d, CutCost A C a b k H d →
    E (grid k H - k) ≤ get d 1

def PositiveDimension (T : M → Prop) : Prop :=
  ∃ a b k, 1 ≤ a ∧ a ≤ b ∧ CutTest S T a b k

def PathPrinciple : Prop :=
  ∀ T, Coded S T → Tree T → PositiveDimension S T → ∃ X, Coded S X ∧ BitPath T X

def SequencePrinciple : Prop :=
  ∀ T, Coded S T → Tree T → PositiveDimension S T → ∃ X, Coded S X ∧ BitTable T X

def PerfectPrinciple : Prop :=
  ∀ T, Coded S T → Tree T → PositiveDimension S T → ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R

def PositivePerfectPrinciple : Prop :=
  ∀ T, Coded S T → Tree T → PositiveDimension S T →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ PositiveDimension S R

def PreserveBound : Prop :=
  ∀ T, Coded S T → Tree T → ∀ a b k, 1 ≤ a → a ≤ b → CutTest S T a b k →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ CutTest S R a b (k+1)

variable {S}

theorem cutTest_iff (r : ModelsRCA0 S) {T : M → Prop} (dt : Coded S T) (tr : Tree T)
    {a b k : M} : CutTest S T a b k ↔ Bound T a b k := by
  let _ : Model M := r.model
  have eq := bound_iff_cutBound (T := T) (a := a) (b := b) (k := k) dt tr
  exact ⟨fun h => eq.mpr fun H A C da dc => h H A da C dc,
    fun h H A da C dc => eq.mp h H A C da dc⟩

theorem keep (r : ModelsRCA0 S) (w : WeakKonig S) : PreserveBound S := by
  let _ : Model M := r.model
  have wk : WKL M := fun T dt tr hi => (path_iff_bitPath T).mpr (w T dt tr hi)
  intro T dt tr a b k ha hab hb
  obtain ⟨m,fm,h⟩ := compact_flow (T := T) wk dt
    (finite_flow (T := T) dt tr ha hab ((cutTest_iff r dt tr).mp hb))
  let R := fun x => 0 < x ∧ 0 < m x
  have dr : Coded S R := show D (fun x => 0 < x ∧ 0 < m x) by internal
  have pr : Perfect R := flow_perfect fm ha hab h
  refine ⟨R,dr,?_,pr,(cutTest_iff r dr pr.1).mpr (flow_bound fm ha hab h)⟩
  intro x hx
  by_contra hnot
  exact hx.2.ne' (((h (ht x)).2.1 x hx.1 le_rfl).1 hnot)

theorem preserve_positive (h : PreserveBound S) : PositivePerfectPrinciple S := by
  rintro T dt tr ⟨a,b,k,ha,hab,hb⟩
  obtain ⟨R,dr,sub,pr,hr⟩ := h T dt tr a b k ha hab hb
  exact ⟨R,dr,sub,pr,a,b,k+1,ha,hab,hr⟩

theorem forget (h : PositivePerfectPrinciple S) : PerfectPrinciple S := by
  intro T dt tr ht
  obtain ⟨R,dr,sub,pr,_⟩ := h T dt tr ht
  exact ⟨R,dr,sub,pr⟩

theorem perfect_sequence (r : ModelsRCA0 S) (h : PerfectPrinciple S) :
    SequencePrinciple S := by
  let _ : Model M := r.model
  intro T dt tr ht
  obtain ⟨R,dr,sub,pr⟩ := h T dt tr ht
  obtain ⟨g,dg,hg,hd⟩ := perfect_table (T := R) dr pr
  exact (table_iff_bitTable T).mp ⟨g,dg,fun i =>
    ⟨(hg i).1,fun j => sub _ ((hg i).2.1 j),(hg i).2.2⟩,hd⟩

theorem sequence_path (r : ModelsRCA0 S) (h : SequencePrinciple S) : PathPrinciple S := by
  intro T dt tr ht
  obtain ⟨X,dx,hx,_⟩ := h T dt tr ht
  exact ⟨_,r.bounded (P := fun i => X (pair 0 i))
    (Matrix.param (P := X) dx (by arith_matrix)),hx 0⟩

theorem reversal (r : ModelsRCA0 S) (h : PathPrinciple S) : WeakKonig S := by
  let _ : Model M := r.model
  have one : One M := by
    rintro T dt tr ⟨a,b,k,ha,hab,hb⟩
    exact (path_iff_bitPath T).mpr (h T dt tr ⟨a,b,k,ha,hab,(cutTest_iff r dt tr).mpr hb⟩)
  exact fun T dt tr hi => (path_iff_bitPath T).mp (one_wkl one T dt tr hi)

/-- In any model of RCA₀ the four finite-cut principles are each equivalent to
weak König's lemma. Heights, exponents, bounds and row indices range over the model. -/
theorem classification (r : ModelsRCA0 S) :
    (PathPrinciple S ↔ WeakKonig S) ∧ (SequencePrinciple S ↔ WeakKonig S) ∧
    (PerfectPrinciple S ↔ WeakKonig S) ∧ (PositivePerfectPrinciple S ↔ WeakKonig S) := by
  have plus := fun w => preserve_positive (keep r w)
  have plain := fun w => forget (plus w)
  have seq := fun w => perfect_sequence r (plain w)
  have path := fun s => reversal r (sequence_path r s)
  have perf := fun p => path (perfect_sequence r p)
  exact ⟨⟨reversal r,fun w => sequence_path r (seq w)⟩,⟨path,seq⟩,
    ⟨perf,plain⟩,⟨fun p => perf (forget p),plus⟩⟩

/-- Preserving the exponent and at least half the cut bound is equivalent to WKL. -/
theorem preserve_bound_iff (r : ModelsRCA0 S) : PreserveBound S ↔ WeakKonig S :=
  ⟨fun h => (classification r).2.2.2.mp (preserve_positive h),keep r⟩

theorem standard_model : @ModelsRCA0 ℕ natArithmetic Set.univ := by
  refine @ModelsRCA0.mk ℕ natArithmetic Set.univ ?_ ?_
  · intro P _ hz hs n
    exact Nat.rec hz hs n
  · intro P _ _; exact Set.mem_univ _

end Positive_Trees.RCA
