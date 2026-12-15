module

public import Positive_Trees.FiniteDNC
public import Positive_Trees.PAFamily
public import Positive_Trees.FlowChoice
public import Positive_Trees.RandomStep

@[expose] public section

namespace Positive_Trees

/-- For any real q below one, a single uniformly computable list of trees
of measure at least q admits an oracle-computable table of paths exactly
for oracles of PA degree. -/
theorem pa_family {q : ℝ} (hq : q < 1) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ i, Closed (unpack (c i))) ∧
      (∀ i, q ≤ Fair.μ.real {x | Path (unpack (c i)) x}) ∧
      ∀ O : Tapes, (∃ g, computes O g ∧ ∀ i, Path (unpack (c i)) (row g i)) ↔ PADegree O := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hq)
    (show (1 : ℝ) / 2 < 1 by norm_num)
  let m := j + 1
  have hm : 2 ≤ 2^m := Nat.le_self_pow (by omega : m ≠ 0) _
  obtain ⟨c, hc, ht, hw, he⟩ := dnc_family m
  refine ⟨c, hc, ht, fun i => ?_, fun O => (he O).trans (pa_iff_finite_dnc O hm).symm⟩
  have hq' : q ≤ ((2 : ℝ)^m - 1) / 2^m := by
    have h : (1 / 2 : ℝ)^m < 1 - q :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)) hj
    rw [div_pow, one_pow] at h
    rw [sub_div, div_self (by positivity)]
    linarith
  apply Fair.measure_ge_of_levels (ht i)
  intro n
  apply hq'.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (width _ _ : ℝ)]
  have h := hw i n
  have hone : 1 ≤ 2^m := by omega
  exact_mod_cast h

/-- A PA oracle computes a perfect subtree of each computable tree with
a finite cut bound, retaining the exponent and half the given bound. -/
theorem PADegree.perfect_of_bound {O : Tapes} (h : PADegree O)
    {s : RealCode} (hs : computes ∅ s) (hc : Closed (unpack s))
    {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk : Flow.Bound (unpack s) a b k) :
    ∃ r, computes O r ∧ PerfectInside (unpack s) (unpack r) ∧
      Flow.Bound (unpack r) a b (k+1) := by
  obtain ⟨z, hz, ht, hi, decode⟩ := ChoiceTree.flow_instance_of_bound hs hc ha hab hk
  obtain ⟨x, hx, hp⟩ := h z hz ht hi
  exact decode O x hx hp

/-- Above measure one half, either bit can be chosen uniformly as the
first bit of paths through a list of trees. -/
theorem constant_first_bits {C : ℕ → Tree}
    (h : ∀ i, 1 / 2 < Fair.μ.real {x | Path (C i) x}) (b : Bool) :
    ∃ Y : ℕ → RealCode, ∀ i, Path (C i) (Y i) ∧ Y i 0 = b := by
  refine Classical.axiomOfChoice (r := fun i (x : RealCode) => Path (C i) x ∧ x 0 = b) ?_
  intro i
  by_contra! bad
  have sub : {x | Path (C i) x} ⊆ cylinder [!b] := by
    intro x hx
    have he : x 0 = !b := by
      have hn := bad x hx
      cases b <;> simp_all only [Bool.not_true, Bool.not_false, Bool.not_eq_true, Bool.not_eq_false]
    change seg x 1 = [!b]
    simp [seg, List.ofFn_succ, he]
  have hc := MeasureTheory.measureReal_mono (μ := Fair.μ) sub
  rw [Fair.cylinder_mass] at hc
  exact (h i).not_ge (by simpa using hc)

end Positive_Trees
