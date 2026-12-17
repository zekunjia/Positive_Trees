module

public import Positive_Trees.Requests
public import Positive_Trees.ArrayRank
public import Positive_Trees.RandomStep
public import Positive_Trees.AdviceStrategies
public import Positive_Trees.SparseOutputs
public import Positive_Trees.OutputDimension
public import Positive_Trees.RCADensityCounts

@[expose] public section

namespace Positive_Trees

/-- A single countable ideal witnesses all these failures, with a fixed
computable counterexample to the ordinary perfect subtree principle. -/
theorem joint_ideal :
    ∃ J : Set RealCode, J.Countable ∧ IsIdeal J ∧ PMinus J ∧ (Domain.fromCodes J).One Positive ∧
      ¬ PPlain J ∧ ¬ PPlus J ∧ ¬ (Domain.fromCodes J).WKL ∧
      ¬ (Domain.fromCodes J).One DimPos ∧ ¬ (Domain.fromCodes J).Minus DimPos ∧
      ¬ (Domain.fromCodes J).Plain DimPos ∧ ¬ (Domain.fromCodes J).Plus DimPos ∧
      Small.code ∈ J ∧ computes ∅ Small.code ∧ Closed (unpack Small.code) ∧
      (∀ n, 3 * 2^n ≤ 4 * width (unpack Small.code) n) ∧
      ∀ r ∈ J, ¬ PerfectInside (unpack Small.code) (unpack r) := by
  obtain ⟨J,hc,hi,hm,hn,tree⟩ := exists_pminus_witness
  obtain ⟨np,nw,no⟩ := hi.not_plain_consequences hn
  obtain ⟨plus,plain,minus,_⟩ := Domain.ideal_classification hi
  exact ⟨J,hc,hi,hm,hm.one hi,hn,np,nw,no,mt minus.mp nw,mt plain.mp nw,mt plus.mp nw,tree⟩

/-- Conditional on the countermodel hypothesis, the very same ideal is a
counterexample to every implication from a measure principle to one of the
three dimension principles. No existence of such an ideal is assumed globally. -/
theorem comparison_if_countermodel {J : Set RealCode} (hi : IsIdeal J)
    (hp : PPlus J) (nw : ¬ (Domain.fromCodes J).WKL) :
    (PPlus J ∧ PPlain J ∧ PMinus J) ∧ ¬ (Domain.fromCodes J).Plus DimPos ∧
      ¬ (Domain.fromCodes J).Plain DimPos ∧ ¬ (Domain.fromCodes J).Minus DimPos := by
  obtain ⟨plus,plain,minus,_⟩ := Domain.ideal_classification hi
  exact ⟨⟨hp,hp.forget,hp.forget.minus hi⟩,mt plus.mp nw,mt plain.mp nw,mt minus.mp nw⟩

namespace Packet

open Fair MeasureTheory

/-- Simultaneous restrictions on all arrays, enumerable trees with a path
through each node, and codes of perfect subtrees. -/
def Restrictions (S : Tree) (d : ℕ) (O : Tapes) : Prop :=
  (∀ g, computes O g → (∀ j, Path S (row g j)) → (iterDeriv (arrayClosure g) d).Finite) ∧
  (∀ U, EnumerableTree O U → (∀ σ, U σ → ∃ x, Path U x ∧ x ∈ cylinder σ) →
    (∀ x, Path U x → Path S x) → (iterDeriv {x | Path U x} d).Finite) ∧
  ∀ r ∈ cone O, ¬ PerfectInside S (unpack r)

variable {S T : Tree} {d : ℕ} {O : Tapes}

private theorem restrictions (hi : invariant S d O) : Restrictions S d O :=
  ⟨fun _ => array_rank hi,fun _ => rank_ce hi,excludes hi⟩

theorem simultaneous_restrictions (ho : O.Finite) (hr : RealTapes O) (hi : invariant S d O) :
    Restrictions S d O ∧ ∀ᵐ x ∂μ, Restrictions S d (insert (tape x) O) :=
  ⟨restrictions hi,(RandomInvariant.step ho hr hi).mono fun _ h => restrictions h⟩

theorem restriction_after_solution (ho : O.Finite) (hr : RealTapes O) (hi : invariant S d O)
    (ht : Closed T) (hp : Positive T) :
    ∃ g, ArraySolution T g ∧ invariant S (d+1) (insert (tape g) O) ∧
      Restrictions S (d+1) (insert (tape g) O) ∧
      ∀ᵐ x ∂μ, Restrictions S (d+1) (insert (tape x) (insert (tape g) O)) := by
  obtain ⟨g,hg,h⟩ := extension S d O ho hr hi T ht hp
  exact ⟨g,hg,h,simultaneous_restrictions (ho.insert _) (hr.adjoin g) h⟩

end Packet

namespace CompactGame

/-- One least fitting size controls the two explicit adaptive games for all alphabets. -/
theorem least_error {ε : ℝ} (hpos : 0 < ε) (he : ε < 1) :
    ∃! r, LeastFit ε r ∧ ∀ k, 2 ≤ k →
      (ExplicitErrorToProb k ε oracleEval ↔ r ≤ k) ∧
      (ExplicitProbToError ε k oracleEval ↔ k ≤ r) := by
  obtain ⟨r,⟨hr,h⟩,unique⟩ := exists_unique_degree hpos he
  have fit := (equivalent_iff hr he).mp h
  refine ⟨r,⟨fit,fun _ => explicit_classification he fit⟩,?_⟩
  rintro k ⟨hk,_⟩
  exact unique k ⟨hk.1,(equivalent_iff hk.1 he).mpr hk⟩

end CompactGame

namespace BoundedUse

open Fair Sharp Separator MeasureTheory Metric

attribute [local instance] PiNat.metricSpace

/-- One covered family has the full Turing cone above the halting problem as
separator spectrum but only a null meagre set of bounded-use outputs of dimension zero. -/
theorem sparse_example {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p) ∧
      {j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x} ∧
        μ.real {x | Path (unpack (c j)) x} < 1}.Infinite ∧
      (∀ A, sepSpectrum (endpointRows d c) (fun i => !(fullRows c i)) A ↔
        computes {tape A} halting) ∧
      μ (wttOutputs (endpointRows d c) (fun i => !(fullRows c i))) = 0 ∧
      IsMeagre (wttOutputs (endpointRows d c) (fun i => !(fullRows c i))) ∧
      dimH (wttOutputs (endpointRows d c) (fun i => !(fullRows c i))) = 0 := by
  obtain ⟨c,hc,ht,hm,mid,hs,p,he⟩ := sparse_rows hd hp
  have cov : ∀ y : RealCode, (∀ j, Path (unpack (c j)) (row y j)) →
      ∃ q ∈ [p], ComputesDNC d y q := fun y h => ⟨p, by simp, he y h⟩
  obtain ⟨null,meagre⟩ := wttOutputs_null_meagre hs
  refine ⟨c,hc,ht,hm,⟨p,he⟩,mid,fun A => ?_,null,meagre,wttOutputs_dimH_zero hs⟩
  have eq := separator_degree_iff hd hc ht hm [p] cov A
  rw [and_iff_left (fun hf => (mid hf).elim)] at eq
  simpa [sepSpectrum,endpointRows,fullRows] using eq

end BoundedUse

namespace RCA

open Reverse

section
variable {M : Type} [Model M] {T : M → Prop} {k H c : M}

private theorem ceil_identity (n : M) : ceil 1 1 n = n := by
  have h := (ceil_le (a := 1) (n := n) zero_lt_one).mp le_rfl
  exact le_antisymm ((ceil_le zero_lt_one).mpr le_rfl) (by simpa using h)

private theorem grid_height (k H : M) : H ≤ grid k H := by
  unfold grid
  rw [two_mul]
  exact (le_self_add.trans le_add_self).trans le_self_add

private theorem scale_level (k H u : M) :
    E H ≤ E k * u ↔ E (grid k H - k) ≤ E (grid k H - H) * u := by
  have gk : k ≤ grid k H := le_self_add.trans le_self_add
  rw [← mul_le_mul_iff_right₀ (E_pos (grid k H - H)), ← E_add, tsub_add_cancel_of_le
    (grid_height k H), mul_left_comm, ← mul_le_mul_iff_right₀ (E_pos k)
    (b := E (grid k H - k)), ← E_add, add_tsub_cancel_of_le gk]

/-- A level is itself a cut: the scaled descendant counts furnish a certificate. -/
private theorem level_certificate (ct : Counts T H c) (tr : Tree T) (k : M) :
    ∃ d, Certificate T 1 1 k H d ∧ get d 1 = E (grid k H - H) * get c 1 := by
  obtain ⟨d,hd⟩ := tab (f := fun x => E (grid k H - H) * get c x) (by internal) (E (H+1))
  have read (x) (hx : 0 < x) (le : ht x ≤ H) :=
    hd x (((ht_iff hx).mp rfl).2.trans_le (E_mono.monotone (add_le_add_left le _)))
  refine ⟨d, ?_, read 1 zero_lt_one (by simp)⟩
  intro x tx le
  have hx := tr.1 x tx
  rw [read x hx le]
  rcases le.eq_or_lt with eq|lt
  · left
    rw [ct.tip _ hx eq tx, mul_one,ceil_identity,eq]
  right
  have h : At (ht x) x := ⟨hx,rfl⟩
  refine ⟨lt, ?_⟩
  rw [ct.add _ hx lt, mul_add,
    read _ h.l.pos (h.l.eq.trans_le (succ_le.mpr lt)),
    read _ h.r.pos (h.r.eq.trans_le (succ_le.mpr lt))]

/-- Conversely, no cut is cheaper than the last level at exponent one. -/
private theorem level_minimum {d : M} (ct : Counts T H c)
    (cert : Certificate T 1 1 k H d) :
    E (grid k H - H) * get c 1 ≤ get d 1 := by
  refine at_one.use (back (H := H)
    (fun i => All i (fun x => E (grid k H - H) * get c x ≤ get d x))
    (by unfold All At; internal) ?_ _ zero_le)
  intro i hi ih x _ hx
  by_cases tx : T x
  · rcases cert x tx (hx.eq.trans_le hi) with cap|⟨lt,step⟩
    · apply le_trans (mul_le_mul_of_nonneg_left (Density.Mass.upper ct hi hx) zero_le)
      rwa [← E_add,tsub_add_tsub_cancel (grid_height k H) hi,← hx.eq,← ceil_identity (ht x)]
    rw [ct.add _ hx.pos lt,mul_add]
    have l := hx.eq.symm.trans_lt lt
    apply le_trans _ step
    exact add_le_add (hx.l.use (ih l)) (hx.r.use (ih l))
  rw [ct.off _ hx.pos (hx.eq.trans_le hi) tx,mul_zero]
  exact zero_le

end

variable {M : Type} [Arithmetic M] {S : Set (Set M)} {T : M → Prop}

/-- Exact level-count interpretation of the internal cut test at exponent one. -/
theorem cut_one_iff (r : ModelsRCA0 S) (dt : Coded S T) (tr : Tree T) (k : M) :
    CutTest S T 1 1 k ↔ ∀ H c, Counts T H c → E H ≤ E k * get c 1 := by
  let _ : Model M := r.model
  rw [cutTest_iff r dt tr]
  constructor
  · intro bound H c ct
    obtain ⟨d,cert,eq⟩ := level_certificate ct tr k
    exact (scale_level k H _).mpr ((bound H d cert).trans_eq eq)
  intro low H d cert
  obtain ⟨c,ct⟩ := counts dt tr H
  exact ((scale_level k H _).mp (low H c ct)).trans (level_minimum ct cert)

theorem positive_iff_cut_one (r : ModelsRCA0 S) (dt : Coded S T) (tr : Tree T) :
    Density.Positive T ↔ ∃ k, CutTest S T 1 1 k := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,(cut_one_iff r dt tr k).mpr fun H c ct =>
      (h H c ct).trans (mul_le_mul_of_nonneg_right (lt_E k).le zero_le)⟩
  rintro ⟨k,h⟩
  exact ⟨E k,(cut_one_iff r dt tr k).mp h⟩

def MeasurePlus (S : Set (Set M)) : Prop :=
  ∀ T, Coded S T → Tree T → Density.Positive T →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R ∧ Density.Positive R

def MeasurePlain (S : Set (Set M)) : Prop :=
  ∀ T, Coded S T → Tree T → Density.Positive T →
    ∃ R, Coded S R ∧ (∀ x, R x → T x) ∧ Perfect R

def MeasureMinus (S : Set (Set M)) : Prop :=
  ∀ T, Coded S T → Tree T → Density.Positive T → ∃ X, Coded S X ∧ BitTable T X

def WeakWeakKonig (S : Set (Set M)) : Prop :=
  ∀ T, Coded S T → Tree T → Density.Positive T → ∃ X, Coded S X ∧ BitPath T X

/-- The ordinary positive-measure implications, with coded objects at every step. -/
theorem measure_chain (r : ModelsRCA0 S) :
    (WeakKonig S → MeasurePlus S) ∧ (MeasurePlus S → MeasurePlain S) ∧
    (MeasurePlain S → MeasureMinus S) ∧ (MeasureMinus S → WeakWeakKonig S) := by
  let _ : Model M := r.model
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro wk T dt tr pos
    obtain ⟨k,hk⟩ := (positive_iff_cut_one r dt tr).mp pos
    obtain ⟨R,dr,sub,pr,hR⟩ := keep r wk T dt tr 1 1 k le_rfl le_rfl hk
    exact ⟨R,dr,sub,pr,(positive_iff_cut_one r dr pr.1).mpr ⟨k+1,hR⟩⟩
  · intro plus T dt tr pos
    obtain ⟨R,dr,sub,pr,_⟩ := plus T dt tr pos
    exact ⟨R,dr,sub,pr⟩
  · intro plain T dt tr pos
    obtain ⟨R,dr,sub,pr⟩ := plain T dt tr pos
    obtain ⟨g,dg,hg,hd⟩ := perfect_table (T := R) dr pr
    exact (table_iff_bitTable T).mp ⟨g,dg,fun i =>
      ⟨(hg i).1,fun j => sub _ ((hg i).2.1 j),(hg i).2.2⟩,hd⟩
  intro minus T dt tr pos
  obtain ⟨X,dx,hx,_⟩ := minus T dt tr pos
  exact ⟨_,r.bounded (P := fun i => X (pair 0 i))
    (Matrix.param (P := X) dx (by arith_matrix)),hx 0⟩

/-- Each of the three dimension hypotheses implies each of the three
ordinary measure principles, even in nonstandard models. -/
theorem dimension_implies_measure (r : ModelsRCA0 S)
    (h : PositivePerfectPrinciple S ∨ PerfectPrinciple S ∨ SequencePrinciple S) :
    MeasurePlus S ∧ MeasurePlain S ∧ MeasureMinus S := by
  obtain ⟨_,seq,plain,plus⟩ := classification r
  have wk := h.elim plus.mp (fun x => x.elim plain.mp seq.mp)
  obtain ⟨a,b,c,_⟩ := measure_chain r
  exact ⟨a wk,b (a wk),c (b (a wk))⟩

end RCA

end Positive_Trees
