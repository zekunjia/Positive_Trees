module

public import Positive_Trees.EndpointDegrees
public import Positive_Trees.FullRows

@[expose] public section

namespace Positive_Trees.BoundedUse

open Sharp Separator Fair Packet.Program

private theorem complement (X : RealCode) : wtt (fun j => !(X j)) X := by
  refine ⟨_, Computable.succ, _, ((Primrec.dom_bool Bool.not).comp
    ((Primrec.list_getD false).comp .snd .fst)).to_comp.partrec, ?_⟩
  rintro _ rfl j
  simp [seg, List.getD_eq_getElem?_getD, -List.ofFn_succ]

/-- The full rows have the weak truth-table degree of the halting set. -/
theorem full_rows_wtt {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    SameWttDegree (fullRows c) halting := by
  classical
  let X : RealCode := fun j => !(fullRows c j)
  have hu : wtt X halting := by
    obtain ⟨a, ha⟩ := presentation hc
    have he : Computable₂ (fun j t => decide (seen a 0 j t)) :=
      ((seen_prim a).comp ((Primrec.const 0).pair Primrec.id)).decide.to_comp
    obtain ⟨p, hp, hh⟩ := index_of_ce (Z := X) he (fun j => by
      simpa [X, fullRows] using nonfull_iff ha ht j 0)
    exact wtt.of_reindex hp.to_comp hh
  have hl : wtt halting X := by
    apply (uniform_endpoint_separator hd hc ht hm ps h).at_oracle
    constructor
    · intro j hj
      have : 0 < d := by omega
      have hlt : 1 - 1 / (d : ℝ) < 1 := sub_lt_self _ (by positivity)
      simp only [X, fullRows, hj, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hlt.ne
    · intro j hj
      simpa [X, fullRows] using hj
  exact ⟨by simpa [X] using (complement X).trans hu, hl.trans (complement (fullRows c))⟩

/-- Every Π⁰₂ set weak truth-table computing the halting set is realized up to weak
truth-table equivalence at a dyadic endpoint by a family with just one extractor. -/
theorem realize_endpoint_wtt_degree {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {Z : RealCode} (hz : IsPi02 Z) (hk : wtt halting Z) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameWttDegree (endpointRows d c) Z ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨c, hc, ht, hm, heven, hodd⟩ := assemble_rows r hz
  refine ⟨c, hc, ht, hm, SameWttDegree.of_join ?_ ?_, even_extractor r heven⟩
  · have hce := even_ce (Z := fun j => endpointRows (2^r) c (2*j)) (r := r)
      (fun j => by rw [endpointRows_spec (2^r) c (2*j), heven, block_measure])
    obtain ⟨_, hb, hce⟩ := hce
    obtain ⟨_, hu, he⟩ := index_of_ce hb hce
    exact (wtt.of_reindex hu.to_comp he).trans hk
  · intro j
    exact Bool.eq_iff_iff.mpr ((endpointRows_spec _ c _).trans (hodd j))

/-- The possible weak truth-table degrees of the exact rows are precisely those of
Π⁰₂ sets to which the halting set is weak truth-table reducible. -/
theorem endpoint_wtt_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (A : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameWttDegree (endpointRows d c) A ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ Z : RealCode, IsPi02 Z ∧ wtt halting Z ∧ SameWttDegree Z A := by
  constructor
  · rintro ⟨c, hc, ht, hm, hdeg, ps, h⟩
    exact ⟨_, endpoint_rows_pi02 hd hc ht hm,
      endpoint_wtt hd hc ht hm ps h, hdeg⟩
  · rintro ⟨Z, hz, hk, he⟩
    obtain ⟨c, hc, ht, hm, hdeg, p, h⟩ := realize_endpoint_wtt_degree hd hp hz hk
    exact ⟨c, hc, ht, hm, hdeg.trans he, [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

end Positive_Trees.BoundedUse
