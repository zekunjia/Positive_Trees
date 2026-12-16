module

public import Positive_Trees.EndpointBoxes
public import Positive_Trees.PAInfinite

@[expose] public section

namespace Positive_Trees.Sharp

open Fair Packet.Program Translations

private theorem clear_prefix {O : Tapes} {E : RealCode} (ho : computes O E) (n : ℕ) :
    computes O (fun j => if j < n then false else E j) := by
  have hp : Primrec (fun k : ℕ => if k.unpair.1 < n then 0 else k.unpair.2) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp .unpair) (.const n)) (.const 0)
      (Primrec.snd.comp .unpair)
  have ht : Total O (fun j => (E j).toNat) := ho
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair ht))
  intro j
  by_cases hj : j < n <;> simp [tape, hj]

theorem no_cover_non_pa {d : ℕ} {c : ℕ → RealCode} {E : RealCode} {O : Tapes}
    (hd : 2 ≤ d) (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (he : exactRows d c E) (hn : ¬PADegree O) (ho : computes O E)
    (ps : Programs) : ¬covers d c ps := by
  intro h
  obtain ⟨n, v, hv, supp, p, hp, bad⟩ := bad_cell hd hc ht hm he hn ho h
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
  have he' : exactRows d b (fun j => if j < n then false else E j) := by
    intro j
    by_cases hj : j < n
    · simp only [hb', hj, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact (hmass j hj).ne'
    · simp [hj, heq j hj, he j]
  obtain ⟨qs, hl, hq⟩ := remove_program ht h hv hu hpref hb' hp bad
  exact no_cover_non_pa hd hb ht' hm' he' hn (clear_prefix ho n) qs hq
termination_by ps.length

end Positive_Trees.Sharp

namespace Positive_Trees

open Fair

/-- Characteristic function of the indices whose path measure equals the threshold. -/
noncomputable def endpointRows (d : ℕ) (c : ℕ → RealCode) : RealCode := by
  classical
  exact fun j => decide (μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ))

private theorem endpointRows_spec (d : ℕ) (c : ℕ → RealCode) :
    Sharp.exactRows d c (endpointRows d c) := by
  intro j
  simp only [endpointRows, decide_eq_true_eq]

/-- At the uniform threshold a finite covering list forces the index set
of rows of exact threshold measure to have PA degree. -/
theorem endpoint_rows_pa {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    PADegree {tape (endpointRows d c)} := by
  by_contra hn
  exact Sharp.no_cover_non_pa hd hc ht hm (endpointRows_spec d c) hn
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) ps h

/-- Infinitely many rows attain the threshold and infinitely many exceed it. -/
theorem endpoint_rows_infinite {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) :
    {j | μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ)}.Infinite ∧
    {j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x}}.Infinite := by
  have hp := endpoint_rows_pa hd hc ht hm ps h
  refine ⟨(infinite_fibers_of_pa hp true).mono (fun j hj => (endpointRows_spec d c j).mp hj),
    (infinite_fibers_of_pa hp false).mono ?_⟩
  intro j hj
  exact lt_of_le_of_ne (hm j) (fun he => Bool.false_ne_true
    ((show endpointRows d c j = false from hj).symm.trans ((endpointRows_spec d c j).mpr he.symm)))

end Positive_Trees
