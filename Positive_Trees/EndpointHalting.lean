module

public import Positive_Trees.SeparatorStage
public import Positive_Trees.EndpointPA
public import Positive_Trees.Halting

@[expose] public section

namespace Positive_Trees.Separator

open Sharp Fair Packet.Program Translations

private theorem failed_cell {d : ℕ} {c : ℕ → RealCode} {X : RealCode} {O : Tapes}
    {ps : Programs} (hd : 2 ≤ d) (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (hs : ∀ j, saturated d (unpack (c j)) → X j = true)
    (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1)
    (hn : ¬computes O halting) (ho : computes O X) (h : covers d c ps) :
    ∃ n, ∃ v ∈ cells n, (∀ j < v.length, supported (unpack (c j)) (v.getD j [])) ∧
      ∃ p ∈ ps, ∀ y, seg y v.length = raw v → ¬ComputesDNC d y p := by
  obtain ⟨a, ha⟩ := presentation hc
  obtain ⟨N, hN, f, hf, hit⟩ := choose_mark hd ha h
  obtain ⟨b, hb, bound⟩ := wait_bound ha ht ho hx
  have total : Total O N := (Partrec.nat_iff.mp hN.partrec).recursiveIn
  obtain ⟨e, t, ht', hi⟩ := late_hit hn hf (hb.comp total)
  obtain ⟨B, hB, hp, hsup⟩ := allowed_product hd ha hm
    (fun j hj he => bound (N e) t ht' j hj (hs j ⟨_, he⟩))
  obtain ⟨v, hv, hin, hmark⟩ := hit e t B hB hp
  have supp := hsup v hv hin
  have good := valid_not_outside ha ht (v := v) (fun j hj => mem_of_supported (supp j hj))
  obtain ⟨p, hmem, wrong⟩ := mark_sound hmark good
  refine ⟨N e, v, hv, supp, p, hmem, ?_⟩
  rintro y hy ⟨g, hg, hrun⟩
  exact hg.2 e (Part.mem_unique (wrong _ hy) (hrun e) ▸ hi)

private theorem no_cover {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    {X : RealCode} {O : Tapes} (hs : ∀ j, saturated d (unpack (c j)) → X j = true)
    (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1)
    (hn : ¬computes O halting) (ho : computes O X) (ps : Programs) : ¬covers d c ps := by
  intro h
  obtain ⟨n, v, hv, supp, p, hp, bad⟩ := failed_cell hd hc ht hm hs hx hn ho h
  have : 0 < d := by omega
  obtain ⟨u, hu, hpref, hmass, hz⟩ := restore_rows
    (show 1 - 1 / (d : ℝ) < 1 from sub_lt_self _ (by positivity)) ht hv supp
  obtain ⟨b, hb, hb'⟩ := shift_codes hc hu
  have ht' (j) : Closed (unpack (b j)) := by rw [hb']; exact shift_closed (ht j) _
  have heq (j) (hj : ¬ j < n) : unpack (b j) = unpack (c j) := by
    rw [hb', hz j (Nat.le_of_not_lt hj)]
    funext w
    simp [shift]
  have hm' (j) : 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (b j)) x} := by
    by_cases hj : j < n
    · rw [hb']
      exact (hmass j hj).le
    · rw [heq j hj]
      exact hm j
  obtain ⟨qs, hl, hq⟩ := remove_program ht h hv hu hpref hb' hp bad
  refine no_cover hd hb ht' hm' ?_ ?_ hn (clear_prefix ho n) qs hq
  · intro j hsat
    by_cases hj : j < n
    · have he := measure_of_saturated hd (hm' j) hsat
      rw [hb'] at he
      exact ((hmass j hj).ne' he).elim
    · rw [heq j hj] at hsat
      simpa [hj] using hs j hsat
  · intro j hj
    by_cases hlt : j < n
    · simp [hlt] at hj
    · rw [heq j hlt]
      exact hx j (by simpa [hlt] using hj)
termination_by ps.length

/-- Every separator of the rows attaining the support bound at a finite level
from the full-measure rows computes the halting problem. -/
theorem support_separator_computes_halting {d : ℕ} (hd : 2 ≤ d)
    {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    {X : RealCode} (hs : ∀ j, saturated d (unpack (c j)) → X j = true)
    (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) :
    computes {tape X} halting := by
  by_contra hn
  exact no_cover hd hc ht hm hs hx hn (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) ps h

/-- Separating the exact-threshold rows from the full-measure rows suffices. -/
theorem separator_computes_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    {X : RealCode} (he : ∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) →
      X j = true) (hx : ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) :
    computes {tape X} halting :=
  support_separator_computes_halting hd hc ht hm ps h
    (fun j hs => he j (measure_of_saturated hd (hm j) hs)) hx

/-- The exact-measure set computes the halting problem. -/
theorem endpoint_computes_halting {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    computes {tape (endpointRows d c)} halting := by
  apply separator_computes_halting hd hc ht hm ps h (fun j => (endpointRows_spec d c j).mpr)
  intro j hj
  rw [(endpointRows_spec d c j).mp hj]
  have : 0 < d := by omega
  exact (sub_lt_self _ (by positivity)).ne

end Positive_Trees.Separator
