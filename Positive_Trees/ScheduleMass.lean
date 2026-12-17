module

public import Positive_Trees.Separation
public import Positive_Trees.Comb

@[expose] public section

open Set Filter MeasureTheory Topology

namespace Positive_Trees.Schedule

open Reservoir Fair Comb

noncomputable section

def rate (h : ℕ) : ℝ := (1/2 : ℝ)^(h+2)
def vol (b h : ℕ) : ℝ := 1 / (2:ℝ)^(schedule b h)
def cell (b h : ℕ) (x : RealCode) := cylinder (seg x (schedule b h))

theorem cell_mass (b h : ℕ) (x : RealCode) : μ.real (cell b h x) = vol b h := by
  simp [cell, cylinder_mass, vol]

theorem vol_pos (b h : ℕ) : 0 < vol b h := by unfold vol; positivity

theorem rate_pos (h : ℕ) : 0 < rate h := by unfold rate; positivity

theorem rate_half (h : ℕ) : rate (h+1) = rate h / 2 := by
  unfold rate
  rw [show h+1+2 = h+2+1 by omega,pow_succ,mul_one_div]

theorem incr (b : ℕ) : StrictMono (schedule b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold schedule
  nlinarith

private theorem ofFn_cylinder_iff {n : ℕ} (x : RealCode) (f : Fin n → Bool) :
    x ∈ cylinder (List.ofFn f) ↔ prefixMap n x = f := by
  simp only [cylinder, mem_ofPred_eq, List.length_ofFn, seg, List.ofFn_inj]
  rfl

private theorem envelope_bound (D Y : Set RealCode) (n : ℕ) {c : ℝ}
    (h : ∀ x ∈ D, μ.real (Y ∩ cylinder (seg x n)) ≤ c * μ.real (cylinder (seg x n))) :
    μ.real (Y ∩ envelope D n) ≤ c * μ.real (envelope D n) := by
  classical
  let V := prefixMap n '' D
  let cell (u : V) := cylinder (List.ofFn u.val)
  have he : envelope D n = ⋃ u : V, cell u := by
    ext x
    change prefixMap n x ∈ V ↔ _
    simp only [mem_iUnion, cell, ofFn_cylinder_iff]
    exact ⟨fun hx => ⟨⟨_, hx⟩, rfl⟩, fun ⟨u, hu⟩ => hu.symm ▸ u.property⟩
  have hd : Pairwise (Function.onFun Disjoint cell) := by
    intro u v hne
    refine Set.disjoint_left.mpr fun x hu hv => ?_
    exact hne (Subtype.ext (((ofFn_cylinder_iff x u.val).mp hu).symm.trans
      ((ofFn_cylinder_iff x v.val).mp hv)))
  have hm : ∀ u, MeasurableSet (cell u) := fun u => (cylinder_clopen _).isClosed.measurableSet
  rw [he, inter_iUnion, measureReal_iUnion_fintype hd hm, Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum ?_)
  intro u _
  obtain ⟨x,hx,he⟩ := u.property
  change prefixMap n x = u.val at he
  simpa only [cell, ← he] using (show μ.real (Y ∩ cylinder (List.ofFn (prefixMap n x))) ≤
    c * μ.real (cylinder (List.ofFn (prefixMap n x))) from h x hx)

theorem small (n : ℕ) {c : ℝ} (hc : 0 < c) : ∃ m ≥ n, rate m < c := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hc (show (1:ℝ)/2 < 1 by norm_num)
  exact ⟨n+k, by omega, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show k ≤ n+k+2 by omega)) hk⟩

theorem rate_anti : Antitone rate :=
  antitone_nat_of_succ_le fun n => by rw [rate_half]; linarith [rate_pos n]

theorem mass_gap {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    vol b (i+1) ≤ rate i * vol b i := by
  unfold rate vol
  rw [one_div, one_div, inv_pow, one_div, ← mul_inv_rev, ← pow_add]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold schedule
  nlinarith

def clean (B : Set RealCode) (b i : ℕ) :=
  {x | rate i * vol b i < μ.real (B ∩ cell b i x)}

theorem clean_closed (B : Set RealCode) (b i : ℕ) : IsClosed (clean B b i) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨cell b i x, ?_, (cylinder_clopen _).isOpen, mem_seg.mpr rfl⟩
  intro y hy h
  have eq : cell b i y = cell b i x := congrArg cylinder (mem_seg.mp hy)
  apply hx
  change rate i * vol b i < μ.real (B ∩ cell b i y) at h
  rwa [eq] at h

theorem loss {B U : Set RealCode} (sub : B ⊆ U) (b i : ℕ)
    (h : ∀ x ∈ U, cell b i x ⊆ U) :
    μ.real (B \ clean B b i) ≤ rate i * μ.real U := by
  let D := B \ clean B b i
  let n := schedule b i
  have he : envelope D n ⊆ U := by
    rintro y ⟨x,hx,eq⟩
    exact h x (sub hx.1) (mem_seg.mpr (congrArg List.ofFn eq.symm))
  refine (measureReal_mono (s₁ := D) (subset_inter sdiff_subset (subset_envelope D n))
    (measure_ne_top μ _)).trans ((envelope_bound D B n ?_).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono he) (rate_pos i).le))
  intro x hx
  change μ.real (B ∩ cell b i x) ≤ rate i * μ.real (cell b i x)
  rw [cell_mass]
  exact le_of_not_gt hx.2

theorem thin {B U : Set RealCode} {b h : ℕ} (hc : IsCompact B) (sub : B ⊆ U)
    (hU : ∀ i > h, ∀ x ∈ U, cell b i x ⊆ U) :
    ∃ D ⊆ B, IsCompact D ∧ μ.real B - rate h * μ.real U ≤ μ.real D ∧
      ∀ i > h, D ⊆ clean B b i := by
  let S : ℕ → Set RealCode := Nat.rec B (fun n D => D ∩ clean B b (h+n+1))
  have mono : Antitone S := antitone_nat_of_succ_le fun _ => inter_subset_left
  have cl (n : ℕ) : IsClosed (S n) := by
    induction n with
    | zero => exact hc.isClosed
    | succ n ih => exact ih.inter (clean_closed _ _ _)
  have step (n : ℕ) : μ.real B - rate h * μ.real U + rate (h+n) * μ.real U ≤ μ.real (S n) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      let C := clean B b (h+n+1)
      have hle : μ.real (S n \ C) ≤ rate (h+n+1) * μ.real U :=
        (measureReal_mono (sdiff_subset_sdiff_left (show S n ⊆ B from mono (Nat.zero_le n)))
          (measure_ne_top μ _)).trans (loss sub b _ (hU _ (by omega)))
      have eq := measureReal_sdiff_add_inter (μ := μ) (s := S n)
        (show MeasurableSet C from (clean_closed _ _ _).measurableSet)
      change _ ≤ μ.real (S n ∩ C)
      rw [rate_half] at hle
      rw [← Nat.add_assoc, rate_half]
      linarith
  refine ⟨⋂ n, S n, iInter_subset S 0, (isClosed_iInter cl).isCompact, ?_, ?_⟩
  · have tend : Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real (⋂ n, S n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun n => (cl n).measurableSet.nullMeasurableSet)
          mono ⟨0, measure_ne_top μ _⟩)
    exact ge_of_tendsto tend (Eventually.of_forall fun n =>
      (le_add_of_nonneg_right (mul_nonneg (rate_pos _).le measureReal_nonneg)).trans (step n))
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show h+1+n = h+n+1 by omega]
    exact (iInter_subset S (n+1)).trans inter_subset_right

theorem dense_at {D : Set RealCode} (hd : IsCompact D) (hp : 0 < μ.real D) (b N : ℕ) :
    ∃ i ≥ N, ∃ x ∈ D, vol b i * (31/32) < μ.real (D ∩ cell b i x) := by
  by_contra! hn
  have tend := (envelope_limit μ hd).const_mul (31/32)
  have h : μ.real D ≤ 31/32 * μ.real D := by
    apply ge_of_tendsto (tend.comp (incr b).tendsto_atTop)
    filter_upwards [eventually_ge_atTop N] with i hi
    refine (measureReal_mono (subset_inter (Subset.refl D) (subset_envelope D (schedule b i)))
      (measure_ne_top μ _)).trans (envelope_bound D D _ ?_)
    intro x hx
    change μ.real (D ∩ cell b i x) ≤ 31/32 * μ.real (cell b i x)
    rw [cell_mass, mul_comm]
    exact hn i hi x hx
  linarith

end
end Positive_Trees.Schedule
