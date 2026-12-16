module

public import Positive_Trees.FiniteBits
public import Positive_Trees.JointDegrees
public import Positive_Trees.JumpBounds
public import Positive_Trees.SeparatorDegrees

public section

namespace Positive_Trees

open Fair Sharp MeasureTheory

theorem computes_diff {O : Tapes} {X Y : RealCode} (hx : computes O X) (hy : computes O Y) :
    computes O (fun i => X i && !(Y i)) := by
  have a : Total O (fun i => (X i).toNat) := hx
  have b : Total O (fun i => (Y i).toNat) := hy
  have hp : Primrec (fun i : ℕ => i.unpair.1 - i.unpair.2) :=
    Primrec.nat_sub.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (a.pair b))
  intro i
  cases h₁ : X i <;> cases h₂ : Y i <;> simp [tape, h₁, h₂]

private theorem diff_degree {N X : RealCode} (hn : computes {tape halting} N)
    (hk : computes {tape X} halting) (hu : ∀ i, X i = true → N i = true) :
    SameDegree X (merge halting (fun i => N i && !(X i))) := by
  constructor
  · exact computes_merge hk (computes_diff (lift_computation hk hn)
      (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)))
  · have eq : (fun i => N i && !(N i && !(X i))) = X := by
      funext i
      cases hi : X i <;> simp [*]
    have h := computes_diff (lift_computation (merge_left halting _) hn)
      (merge_right halting (fun i => N i && !(X i)))
    rwa [eq] at h

/-- The saturated/full separator degrees are the joins of the halting degree
with the degrees of subsets of the nonfull, nonsaturated rows. -/
theorem fixed_profile {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    (A : RealCode) :
    sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
      profile (fun i => !(Separator.fullRows c i) && !(saturatedRows d c i)) A := by
  let N : RealCode := fun i => !(Separator.fullRows c i)
  have hn : computes {tape halting} N :=
    Separator.flip (Separator.full_rows_equiv_halting hd hc ht hm ps h).2
  have deg (X : RealCode) (hl : ∀ i, saturatedRows d c i = true → X i = true)
      (hu : ∀ i, X i = true → N i = true) :
      SameDegree X (merge halting (fun i => N i && !(X i))) := by
    refine diff_degree hn ?_ hu
    apply Separator.support_separator_computes_halting hd hc ht hm ps h
      (fun j hj => hl j ((saturatedRows_spec d c j).mpr hj))
    intro j hj
    simpa [N, Separator.fullRows] using hu j hj
  constructor
  · rintro ⟨X, hl, hu, hx⟩
    have H := deg X hl hu
    refine ⟨_, ?_, degree_trans ⟨H.2, H.1⟩ hx⟩
    intro i hi
    obtain ⟨hi, hx⟩ := Bool.and_eq_true_iff.mp hi
    refine Bool.and_eq_true_iff.mpr ⟨hi, ?_⟩
    cases e : saturatedRows d c i
    · rfl
    · simp [hl i e] at hx
  · rintro ⟨Y, hy, hya⟩
    have sub (i) (hi : Y i = true) : N i = true ∧ saturatedRows d c i = false := by
      simpa [N] using hy i hi
    let X : RealCode := fun i => N i && !(Y i)
    have hl (i) (hi : saturatedRows d c i = true) : X i = true := by
      have he := measure_of_saturated hd (hm i) ((saturatedRows_spec d c i).mp hi)
      have : 0 < d := by omega
      have hy' : Y i ≠ true := fun e => Bool.false_ne_true ((sub i e).2.symm.trans hi)
      simp [X, N, Separator.fullRows, he, this.ne', hy']
    have hu (i) (hi : X i = true) : N i = true := (Bool.and_eq_true_iff.mp hi).1
    have eq : (fun i => N i && !(X i)) = Y := by
      funext i
      cases hi : Y i
      · simp [X, hi]
      · simp [X, hi, (sub i hi).1]
    refine ⟨X, hl, hu, degree_trans (deg X hl hu) ?_⟩
    rwa [eq]

private theorem odd_profile (D A : RealCode) :
    profile (merge (fun _ => false) D) A ↔ profile D A := by
  have lift (Y Z : RealCode) (hy : ∀ i, Y (2*i) = false) (hz : ∀ i, Y (2*i+1) = Z i) :
      SameDegree (merge halting Y) (merge halting Z) := by
    have H : SameDegree Y Z := by
      refine Separator.join_degree ?_ hz
      apply Nat.RecursiveIn.of_eq (Total.const 0)
      intro j
      simp [tape, hy]
    exact ⟨computes_merge (merge_left _ _) (lift_computation (merge_right _ _) H.1),
      computes_merge (merge_left _ _) (lift_computation (merge_right _ _) H.2)⟩
  constructor
  · rintro ⟨Y, hy, ha⟩
    have he (i) : Y (2*i) = false := by simpa [merge] using hy (2*i)
    have H := lift Y (fun i => Y (2*i+1)) he (fun _ => rfl)
    refine ⟨_, ?_, degree_trans ⟨H.2, H.1⟩ ha⟩
    intro i
    simpa [merge, show (2*i+1) / 2 = i by omega] using hy (2*i+1)
  · rintro ⟨Z, hz, ha⟩
    refine ⟨merge (fun _ => false) Z, ?_, degree_trans (lift _ Z ?_ ?_) ha⟩
    · intro i
      by_cases h : i % 2 = 0 <;> simp [merge, h]
      exact hz _
    · intro i
      simp [merge]
    · intro i
      simp [merge, show (2*i+1) / 2 = i by omega]

/-- Every Π⁰₂ parameter is realized using only exact and full rows and one extractor. -/
theorem realize_profile {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {D : RealCode} (hD : IsPi02 D) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      (∀ j, endpointRows d c j = !(Separator.fullRows c j)) ∧
      (∀ j, (!(Separator.fullRows c j) && !(saturatedRows d c j)) =
        (if j % 2 = 0 then false else D (j/2))) ∧
      (∀ A, sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A ↔
        profile D A) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | zero => simp at hd
  | succ r =>
    have all : IsPi02 (fun _ => true) := ⟨fun _ _ _ => true, .const true, by simp⟩
    obtain ⟨b, hb, ht, hm, hE, hI⟩ := code_joint_rows r all hD
    obtain ⟨c, hc, ht', hm', he, ho⟩ := interleave_blocks (r+1) hb ht hm
    obtain ⟨p, hp⟩ := even_extractor (r+1) he
    let d := 2^(r+1)
    have odd (i) : endpointRows d c (2*i+1) = true := by
      rw [endpointRows_spec d c _, ho]
      exact (hE i).mpr rfl
    have hn (j) : endpointRows d c j = !(Separator.fullRows c j) := by
      apply Bool.eq_iff_iff.mpr
      rw [endpointRows_spec d c j]
      simp only [Separator.fullRows, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · intro h
        rw [h]
        have : 0 < d := by unfold d; positivity
        exact (sub_lt_self _ (by positivity)).ne
      · intro h
        by_cases hh : j % 2 = 0
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
          rw [he] at h ⊢
          apply (block_measure _ _).mpr
          by_contra hne
          have hall : {x | Path (unpack (DNCFamily.codes (r+1) i)) x} = Set.univ := by
            apply Set.eq_univ_of_forall
            intro x
            exact (DNCFamily.path_iff _ _ _).mpr fun hv =>
              hne ⟨_, DNCFamily.block_lt x _, hv⟩
          apply h
          rw [hall, probReal_univ]
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
          exact (endpointRows_spec d c _).mp (odd i)
    have hf (j) : (!(Separator.fullRows c j) && !(saturatedRows d c j)) =
        merge (fun _ => false) D j := by
      rw [← hn]
      by_cases hh : j % 2 = 0
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
        have h := hm' (2*i)
        rw [he] at h
        have eq : saturatedRows d c (2*i) = endpointRows d c (2*i) := by
          apply Bool.eq_iff_iff.mpr
          rw [saturatedRows_spec, endpointRows_spec, he, block_saturated hd i h]
        simp [eq, merge]
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
        have eq : saturatedRows d c (2*i+1) = !(D i) := by
          apply Bool.eq_iff_iff.mpr
          rw [saturatedRows_spec, ho, hI]
          simp
        simp [odd, eq, merge, show (2*i+1) / 2 = i by omega]
    refine ⟨c, hc, ht', hm', hn, hf, fun A => ?_, p, hp⟩
    rw [fixed_profile hd hc ht' hm' [p] (fun y hy => ⟨p, by simp, hp y hy⟩),
      funext hf, odd_profile]

end Positive_Trees
