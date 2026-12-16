module

public import Positive_Trees.SaturatedDegrees
public import Positive_Trees.WttDegrees

public section

namespace Positive_Trees.BoundedUse

open Fair Sharp Separator

/-- The finitely saturated rows weak truth-table compute the halting set. -/
theorem saturated_rows_wtt {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    wtt halting (saturatedRows d c) := by
  apply (uniform_support_separator hd hc ht hm ps h).at_oracle
  refine ⟨fun j => (saturatedRows_spec d c j).mpr, ?_⟩
  intro j hj
  rw [measure_of_saturated hd (hm j) ((saturatedRows_spec d c j).mp hj)]
  have : 0 < d := by omega
  exact (sub_lt_self _ (by positivity)).ne

/-- A single extractor realizes each eligible pair of weak truth-table degrees. -/
theorem realize_joint_wtt_degrees {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {P B : RealCode} (hP : IsPi02 P) (hB : IsPi02 B)
    (hk : wtt halting P) (hi : wtt halting (fun i => P i && !(B i))) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameWttDegree (endpointRows d c) P ∧
      SameWttDegree (saturatedRows d c) (fun i => P i && !(B i)) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | zero => simp at hd
  | succ r =>
    obtain ⟨b, hb, ht, hm, hE, hI⟩ := code_joint_rows r hP hB
    obtain ⟨c, hc, ht', hm', he, ho⟩ := interleave_blocks (r+1) hb ht hm
    have hce := even_ce (Z := fun j => endpointRows (2^(r+1)) c (2*j)) (r := r+1)
      (fun j => by rw [endpointRows_spec _ c (2*j), he, block_measure])
    obtain ⟨_, hu, hv⟩ := hce
    obtain ⟨_, hx, hy⟩ := index_of_ce hu hv
    have hw := wtt.of_reindex hx.to_comp hy
    refine ⟨c, hc, ht', hm', SameWttDegree.of_join (hw.trans hk) ?_,
      SameWttDegree.of_join ?_ ?_, even_extractor (r+1) he⟩
    · intro j
      apply Bool.eq_iff_iff.mpr
      rw [endpointRows_spec _ c _, ho, hE]
    · have eq : (fun j => saturatedRows (2^(r+1)) c (2*j)) =
          (fun j => endpointRows (2^(r+1)) c (2*j)) := by
        funext j
        apply Bool.eq_iff_iff.mpr
        have h := hm' (2*j)
        rw [he] at h
        rw [saturatedRows_spec, endpointRows_spec, he, block_saturated hd j h]
      rw [eq]
      exact hw.trans hi
    · intro j
      apply Bool.eq_iff_iff.mpr
      rw [saturatedRows_spec _ c _, ho, hI]
      simp

/-- Joint weak truth-table degrees of the exact and finitely saturated rows. -/
theorem joint_wtt_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (A D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameWttDegree (endpointRows d c) A ∧ SameWttDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ P B : RealCode, IsPi02 P ∧ IsPi02 B ∧ wtt halting P ∧
      wtt halting (fun i => P i && !(B i)) ∧ SameWttDegree P A ∧
      SameWttDegree (fun i => P i && !(B i)) D := by
  constructor
  · rintro ⟨c, hc, ht, hm, hA, hD, ps, h⟩
    obtain ⟨B, hB, he⟩ := saturated_rows_diff_pi02 hd hc ht hm
    refine ⟨endpointRows d c, B, endpoint_rows_pi02 hd hc ht hm, hB,
      endpoint_wtt hd hc ht hm ps h, ?_, hA, ?_⟩
    · rw [← he]
      exact saturated_rows_wtt hd hc ht hm ps h
    · rwa [← he]
  · rintro ⟨P, B, hP, hB, hk, hi, hA, hD⟩
    obtain ⟨c, hc, ht, hm, he, hs, p, h⟩ := realize_joint_wtt_degrees hd hp hP hB hk hi
    exact ⟨c, hc, ht, hm, SameWttDegree.trans he hA, SameWttDegree.trans hs hD,
      [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

theorem merge_left (A P : RealCode) : wtt A (merge A P) := by
  apply wtt.of_reindex (Primrec.nat_mul.comp (.const 2) .id).to_comp
  intro j
  simp [merge]

theorem pad_wtt (A P B : RealCode) :
    SameWttDegree (fun i => merge A P i && !(merge (fun _ => true) B i))
      (fun i => P i && !(B i)) := by
  apply SameWttDegree.of_join
  · refine ⟨_, Computable.const 0, _, (Computable.const false).partrec, ?_⟩
    rintro _ rfl j
    simp [merge]
  · intro j
    simp [merge, show (2*j + 1) / 2 = j by omega]

/-- The weak truth-table degrees of the finitely saturated rows are exactly those
of differences of Π⁰₂ sets weak truth-table computing the halting set. -/
theorem saturated_wtt_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (D : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameWttDegree (saturatedRows d c) D ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ P B : RealCode, IsPi02 P ∧ IsPi02 B ∧
      wtt halting (fun i => P i && !(B i)) ∧
      SameWttDegree (fun i => P i && !(B i)) D := by
  constructor
  · rintro ⟨c, hc, ht, hm, hs, ps, h⟩
    obtain ⟨B, hb, he⟩ := saturated_rows_diff_pi02 hd hc ht hm
    refine ⟨endpointRows d c, B, endpoint_rows_pi02 hd hc ht hm, hb, ?_⟩
    rw [← he]
    exact ⟨saturated_rows_wtt hd hc ht hm ps h, hs⟩
  · rintro ⟨P, B, hP, hB, hk, hs⟩
    have ht : IsPi02 (fun _ => true) := ⟨fun _ _ _ => true, .const true, by simp⟩
    have hv := pad_wtt halting P B
    obtain ⟨c, hc, ht', hm, _, hi, p, h⟩ := realize_joint_wtt_degrees hd hp
      (merge_pi02 halting_pi02 hP) (merge_pi02 ht hB) (merge_left _ _) (hk.trans hv.2)
    exact ⟨c, hc, ht', hm, hi.trans (hv.trans hs), [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

end Positive_Trees.BoundedUse
