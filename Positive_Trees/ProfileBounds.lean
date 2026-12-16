module

public import Positive_Trees.Profile

public section

namespace Positive_Trees

open Fair MeasureTheory

private theorem free_pi02 {N E B : RealCode} (hn : computes {tape halting} N)
    (hb : IsPi02 B) (hm : {i | N i = true ∧ E i ≠ true}.Finite) :
    IsPi02 (fun i => N i && !(E i && !(B i))) := by
  let M : RealCode := fun i => N i && !(E i)
  have m : Total {tape halting} (fun i => (M i).toNat) :=
    finite_computes (Z := M) (by simpa [M] using hm)
  have n : Total {tape halting} (fun i => (N i).toNat) := hn
  obtain ⟨f, hf, hs⟩ := pi02_forall hb
  have hp : Primrec (fun i : ℕ => if i.unpair.1 = 0 then 0 else
      if i.unpair.2.unpair.1 = 0 then i.unpair.2.unpair.2 else 1) := by
    have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 0)) (.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp r) (.const 0))
        (Primrec.snd.comp r) (.const 1))
  refine pi02_of_forall ((Total.prim hp).comp ((n.comp .left).pair
    ((m.comp .left).pair hf))) fun i => ?_
  cases hn' : N i <;> cases he : E i <;> simp [M, hn', he, hs]

/-- Every saturated/full separator spectrum has a Π⁰₂ parameter, infinite
precisely when the set of nonfull nonsaturated rows is infinite. -/
theorem profile_exists {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    ∃ D : RealCode, IsPi02 D ∧
      ({i | D i = true}.Infinite ↔
        {i | (!(Separator.fullRows c i) && !(saturatedRows d c i)) = true}.Infinite) ∧
      ∀ A, sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        profile D A := by
  let N : RealCode := fun i => !(Separator.fullRows c i)
  let E := endpointRows d c
  let I := saturatedRows d c
  have hn : computes {tape halting} N :=
    Separator.flip (Separator.full_rows_equiv_halting hd hc ht hm ps h).2
  have hi (i) (h : I i = true) : E i = true :=
    (endpointRows_spec d c i).mpr (Sharp.measure_of_saturated hd (hm i)
      ((saturatedRows_spec d c i).mp h))
  by_cases hf : {i | N i = true ∧ E i ≠ true}.Finite
  · refine ⟨fun i => N i && !(I i), ?_, Iff.rfl, fixed_profile hd hc ht hm ps h⟩
    obtain ⟨B, hb, he⟩ := saturated_rows_diff_pi02 hd hc ht hm
    unfold I
    rw [he]
    exact free_pi02 hn hb hf
  have mid : {i | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c i)) x} ∧
      μ.real {x | Path (unpack (c i)) x} < 1}.Infinite := by
    apply Set.Infinite.mono _ hf
    rintro i ⟨hn, he⟩
    exact ⟨(hm i).lt_of_ne fun e => he ((endpointRows_spec d c i).mpr e.symm),
      measureReal_le_one.lt_of_ne (by simpa [N, Separator.fullRows] using hn)⟩
  refine ⟨fun _ => true, ⟨fun _ _ _ => true, .const true, by simp⟩, ?_, fun A => ?_⟩
  · refine iff_of_true (by simpa using Set.infinite_univ (α := ℕ)) (Set.Infinite.mono ?_ hf)
    rintro i ⟨hn, he⟩
    have hne : I i ≠ true := fun e => he (hi i e)
    change (N i && !(I i)) = true
    simp [hn, hne]
  constructor
  · intro ha
    obtain ⟨Y, _, hya⟩ := (fixed_profile hd hc ht hm ps h A).mp ha
    exact ⟨Y, fun _ _ => rfl, hya⟩
  · rintro ⟨Y, _, hya⟩
    obtain ⟨X, hl, hu, hx⟩ := (separator_degree_iff hd hc ht hm ps h A).mpr
      ⟨lift_computation hya.2 (merge_left _ _), fun e => (mid e).elim⟩
    exact ⟨X, fun i h => hl i ((endpointRows_spec d c i).mp (hi i h)),
      fun i h => by simpa [Separator.fullRows] using hu i h, hx⟩

theorem profile_base (D : RealCode) {A : RealCode} (ha : SameDegree halting A) :
    profile D A := by
  have hempty : computes {tape halting} (fun _ => false) :=
    finite_computes (by simp)
  exact ⟨fun _ => false, by simp, degree_trans
    ⟨merge_left _ _, merge_computes hempty⟩ ha⟩

/-- Finitely many free rows give exactly the halting degree. -/
theorem finite_free_spectrum {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    (hf : {i | (!(Separator.fullRows c i) && !(saturatedRows d c i)) = true}.Finite)
    (A : RealCode) :
    sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
      SameDegree halting A := by
  rw [fixed_profile hd hc ht hm ps h]
  refine ⟨?_, profile_base _⟩
  rintro ⟨Y, hy, ha⟩
  have hY : computes {tape halting} Y := finite_computes (hf.subset fun i => hy i)
  exact degree_trans ⟨merge_computes hY, merge_left _ _⟩ ha

end Positive_Trees
