module

public import Positive_Trees.WttHalting
public import Positive_Trees.EndpointPA

@[expose] public section

namespace Positive_Trees.BoundedUse

open Sharp Separator Fair Packet.Program Translations

private theorem clear_bits {S T : Set RealCode} {Y : RealCode}
    (n : ℕ) (hs : ∀ X ∈ S, (fun j => if j < n then false else X j) ∈ T)
    (h : uniformWtt Y T) : uniformWtt Y S := by
  obtain ⟨u, hu, f, hf, spec⟩ := h
  let trim (w : Word) :=
    (List.range w.length).map (fun j => if j < n then false else w.getD j false)
  have ht : Primrec trim :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.ite (Primrec.nat_lt.comp .snd (.const n)) (.const false)
        ((Primrec.list_getD false).comp .fst .snd)).to₂
  have eq (X k) : trim (seg X k) = seg (fun j => if j < n then false else X j) k := by
    apply List.ext_getElem (by simp [trim])
    intro j _ hj
    rw [seg_length] at hj
    simp [trim, seg, List.getD_eq_getElem?_getD, hj]
  refine ⟨u, hu, _, hf.comp (Computable.fst.pair (ht.to_comp.comp .snd)), ?_⟩
  intro X hX j
  simpa only [eq] using spec _ (hs X hX) j

/-- A single weak truth-table reduction computes the halting set from any
separator of finitely saturated rows from full rows of the given family. -/
theorem uniform_support_separator {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    uniformWtt halting {X |
      (∀ j, saturated d (unpack (c j)) → X j = true) ∧
      (∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1)} := by
  by_cases bad : ∃ n, ∃ v ∈ cells n,
      (∀ j < v.length, supported (unpack (c j)) (v.getD j [])) ∧
      ∃ p ∈ ps, ∀ y, seg y v.length = raw v → ¬ComputesDNC d y p
  · obtain ⟨n, v, hv, supp, p, hp, wrong⟩ := bad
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
    obtain ⟨qs, hl, hq⟩ := remove_program ht h hv hu hpref hb' hp wrong
    refine clear_bits n ?_ (uniform_support_separator hd hb ht' hm' qs hq)
    rintro X ⟨hs, hx⟩
    constructor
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
  obtain ⟨a, ha⟩ := presentation hc
  obtain ⟨N, hN, f, hf, hit⟩ := choose_mark hd ha h
  refine uniform_of_avoidance ha ht (fun _ hX => hX.2) hN hf ?_
  intro X hX e t hr hi
  obtain ⟨B, hB, hp, hsup⟩ := allowed_product hd ha hm (n := N e) (t := t)
    (fun j hj he => hr j hj (by
      simpa [seg, List.getD_eq_getElem?_getD, hj] using hX.1 j ⟨_, he⟩))
  obtain ⟨v, hv, hin, hmark⟩ := hit e t B hB hp
  have supp := hsup v hv hin
  have good := valid_not_outside ha ht (v := v) (fun j hj => mem_of_supported (supp j hj))
  obtain ⟨p, hmem, wrong⟩ := mark_sound hmark good
  apply bad
  refine ⟨N e, v, hv, supp, p, hmem, ?_⟩
  rintro y hy ⟨g, hg, hrun⟩
  exact hg.2 e (Part.mem_unique (wrong _ hy) (hrun e) ▸ hi)
termination_by ps.length

/-- One weak truth-table reduction works for all separators of exact from full rows. -/
theorem uniform_endpoint_separator {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    uniformWtt halting {X |
      (∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) → X j = true) ∧
      (∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1)} := by
  obtain ⟨u, hu, f, hf, hs⟩ := uniform_support_separator hd hc ht hm ps h
  exact ⟨u, hu, f, hf, fun X hX => hs X
    ⟨fun j hj => hX.1 j (measure_of_saturated hd (hm j) hj), hX.2⟩⟩

/-- The exact-measure index set of a covered family weak truth-table computes K. -/
theorem endpoint_wtt {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    wtt halting (endpointRows d c) := by
  apply (uniform_endpoint_separator hd hc ht hm ps h).at_oracle
  refine ⟨fun j => (endpointRows_spec d c j).mpr, fun j hj => ?_⟩
  rw [(endpointRows_spec _ _ j).mp hj]
  have : 0 < d := by omega
  exact (sub_lt_self _ (by positivity)).ne

end Positive_Trees.BoundedUse
