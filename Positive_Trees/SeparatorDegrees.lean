module

public import Positive_Trees.EndpointDegrees
public import Positive_Trees.FullRows

public section

namespace Positive_Trees

open Fair MeasureTheory

private theorem via {O : Tapes} {X : RealCode} {f : PF} (hx : computes O X)
    (hf : Nat.RecursiveIn {tape X} f) : Nat.RecursiveIn O f := by
  apply Nat.RecursiveIn.subst hf
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact hx

private theorem free_step {E Y : RealCode} (he : IsPi02 E)
    (hy : computes {tape halting} Y) (hi : {i | E i ≠ true ∧ Y i = true}.Infinite) :
    ∃ g, Total {tape halting} g ∧ ∀ n, n < g n ∧ E (g n) ≠ true ∧ Y (g n) = true := by
  classical
  obtain ⟨R, hr, he⟩ := he
  let Z : RealCode := fun p => decide (∃ s, R p.unpair.1 p.unpair.2 s = true)
  have hz : computes {tape halting} Z := by
    have hb : Computable₂ (fun p s : ℕ => R p.unpair.1 p.unpair.2 s) :=
      hr.comp ((((Primrec.fst.comp .unpair).to_comp).comp .fst).pair
        ((((Primrec.snd.comp .unpair).to_comp).comp .fst).pair .snd))
    exact computes_of_ce (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) hb
      fun i => by simp [Z]
  let test (p : ℕ) := if p.unpair.1 < p.unpair.2.unpair.1 ∧
    Y p.unpair.2.unpair.1 = true ∧ Z p.unpair.2 ≠ true then 0 else 1
  have ht : Total {tape halting} test := by
    let check (p : ℕ) := if p.unpair.1.unpair.1 < p.unpair.1.unpair.2.unpair.1 ∧
      p.unpair.2.unpair.1 = 1 ∧ p.unpair.2.unpair.2 = 0 then 0 else 1
    have hp : Primrec check := by
      have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
      exact Primrec.ite ((Primrec.nat_lt.comp (Primrec.fst.comp l)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp l)))).and
          ((Primrec.eq.comp (Primrec.fst.comp r) (.const 1)).and
            (Primrec.eq.comp (Primrec.snd.comp r) (.const 0)))) (.const 0) (.const 1)
    have y : Total {tape halting} (fun i => (Y i).toNat) := hy
    have z : Total {tape halting} (fun i => (Z i).toNat) := hz
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair
      ((y.comp (.comp .left .right)).pair (z.comp .right))))
    intro p
    simp [test, check]
  have ex (n) : ∃ k, test (Nat.pair n k) = 0 := by
    obtain ⟨i, ⟨hne, hiy⟩, hnot⟩ := hi.exists_notMem_finset (Finset.range (n+1))
    have hlt : n < i := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hnot))
    rw [Ne, he] at hne
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    exact ⟨Nat.pair i k, by simp [test, Z, hlt, hiy, hk]⟩
  refine ⟨_, Total.left.comp (Total.least ht ex), fun n => ?_⟩
  let k := Nat.find (ex n)
  have hk : n < k.unpair.1 ∧ Y k.unpair.1 = true ∧ Z k ≠ true := by
    simpa [test, k] using Nat.find_spec (ex n)
  refine ⟨hk.1, fun h => hk.2.2 ?_, hk.2.1⟩
  exact decide_eq_true ((he _).mp h k.unpair.2)

private theorem increasing_range {O : Tapes} {g : ℕ → ℕ} (hg : Total O g)
    (hlt : ∀ n, n < g n) :
    ∃ m v, Total O m ∧ Total O v ∧ (∀ j, v (m j) = j) ∧ ∀ j, m j ∈ Set.range g := by
  let m (j : ℕ) := g^[j+1] 0
  have hm : Total O m := by
    apply Nat.RecursiveIn.of_eq (hg.iterate.comp ((Total.const 0).pair (.prim .succ)))
    intro j
    simp [m]
  have mono : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact (hlt (m j)).trans_eq (Function.iterate_succ_apply' g (j+1) 0).symm
  let f (p : ℕ) := p.unpair.1 - m p.unpair.2
  have hf : Total O f := by
    have hp : Primrec (fun p : ℕ => p.unpair.1 - p.unpair.2) :=
      Primrec.nat_sub.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (Total.left.pair (hm.comp .right)))
    intro p
    simp [f]
  have ex (i : ℕ) : ∃ j, f (Nat.pair i j) = 0 :=
    ⟨i, by simpa [f, Nat.sub_eq_zero_iff_le] using (mono.le_apply (x := i))⟩
  refine ⟨m, _, hm, Total.least hf ex, fun j => ?_, fun j => ?_⟩
  · apply le_antisymm (Nat.find_min' _ (by simp [f]))
    apply mono.le_iff_le.mp
    simpa [f, Nat.sub_eq_zero_iff_le] using Nat.find_spec (ex (m j))
  · exact ⟨_, (Function.iterate_succ_apply' g j 0).symm⟩

private theorem prefix_change {O : Tapes} {X Y : RealCode} (hy : computes O Y)
    (n : ℕ) (h : ∀ i, n < i → X i = Y i) : computes O X := by
  have hp : Primrec (fun p : ℕ => if p.unpair.1 ≤ n
      then ((seg X (n+1)).getD p.unpair.1 false).toNat else p.unpair.2) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp .unpair) (.const n))
      ((Primrec.dom_bool Bool.toNat).comp
        ((Primrec.list_getD false).comp (.const _) (Primrec.fst.comp .unpair)))
      (Primrec.snd.comp .unpair)
  have y : Total O (fun i => (Y i).toNat) := hy
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair y))
  intro i
  by_cases hi : i ≤ n
  · simp [tape, hi, seg, -List.ofFn_succ, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]
  · simp [tape, hi, h i (not_le.mp hi)]

private theorem code_bits {O : Tapes} {m v : ℕ → ℕ} (hm : Total O m) (hv : Total O v)
    {A Y : RealCode} (ha : computes O A) (hy : computes O Y) :
    computes O (fun i => if m (v i) = i then A (v i) else Y i) := by
  have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hp : Primrec (fun p : ℕ => if p.unpair.1.unpair.1 = p.unpair.1.unpair.2
      then p.unpair.2.unpair.1 else p.unpair.2.unpair.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp l) (Primrec.snd.comp l))
      (Primrec.fst.comp r) (Primrec.snd.comp r)
  have a : Total O (fun i => (A i).toNat) := ha
  have y : Total O (fun i => (Y i).toNat) := hy
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
    (((hm.comp hv).pair (.prim .id)).pair ((a.comp hv).pair y)))
  intro i
  by_cases hi : m (v i) = i <;> simp [tape, hi]

private theorem degrees {E Y : RealCode} (he : IsPi02 E) (hy : computes {tape halting} Y)
    (hsub : ∀ i, E i = true → Y i = true)
    (hk : ∀ X : RealCode, (∀ i, E i = true → X i = true) →
      (∀ i, X i = true → Y i = true) → computes {tape X} halting) (A : RealCode) :
    (∃ X : RealCode, (∀ i, E i = true → X i = true) ∧
      (∀ i, X i = true → Y i = true) ∧ SameDegree X A) ↔
    computes {tape A} halting ∧
      ({i | E i ≠ true ∧ Y i = true}.Finite → computes {tape halting} A) := by
  constructor
  · rintro ⟨X, hl, hu, hxa, hax⟩
    refine ⟨via hax (hk X hl hu), fun hf => ?_⟩
    obtain ⟨n, hn⟩ := hf.bddAbove
    refine via (prefix_change hy (X := X) n ?_) hxa
    intro i hi
    apply Bool.eq_iff_iff.mpr
    exact ⟨hu i, fun h => hl _ (by_contra fun hne => hi.not_ge (hn ⟨hne, h⟩))⟩
  · rintro ⟨ha, hfin⟩
    have hya : computes {tape A} Y := via ha hy
    by_cases hf : {i | E i ≠ true ∧ Y i = true}.Finite
    · exact ⟨Y, hsub, fun _ h => h, via (hk Y hsub (fun _ h => h)) (hfin hf), hya⟩
    obtain ⟨g, hg, hg'⟩ := free_step he hy hf
    obtain ⟨m, v, hm, hv, hinv, hr⟩ := increasing_range hg (fun i => (hg' i).1)
    let X : RealCode := fun i => if m (v i) = i then A (v i) else Y i
    have hfree (i) (hi : m (v i) = i) : E i ≠ true ∧ Y i = true := by
      obtain ⟨j, hj⟩ := hr (v i)
      rw [← hj.trans hi]
      exact (hg' j).2
    have hl (i) (hi : E i = true) : X i = true :=
      (ite_eq_right (fun h => (hfree i h).1 hi)).trans (hsub _ hi)
    have hu (i) (hi : X i = true) : Y i = true := by
      by_cases h : m (v i) = i
      · exact (hfree i h).2
      · simpa [X, h] using hi
    have hm' : Total {tape A} m := via ha hm
    have hv' : Total {tape A} v := via ha hv
    refine ⟨X, hl, hu, ?_, code_bits hm' hv' (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) hya⟩
    have ht : Total {tape X} m := via (hk X hl hu) hm
    have hx : Total {tape X} (fun i => (X i).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    apply Nat.RecursiveIn.of_eq (hx.comp ht)
    intro i
    simp [X, hinv, tape]

/-- For one covered family, separators of the exact rows from the full rows
realize just the halting degree if finitely many rows are intermediate,
and every degree at least the halting degree otherwise. -/
theorem separator_degree_iff {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) (A : RealCode) :
    (∃ X : RealCode, (∀ j, μ.real {x | Path (unpack (c j)) x} = 1 - 1 / (d : ℝ) →
        X j = true) ∧ (∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1) ∧
      SameDegree X A) ↔
    computes {tape A} halting ∧
      ({j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x} ∧
        μ.real {x | Path (unpack (c j)) x} < 1}.Finite → computes {tape halting} A) := by
  let Y : RealCode := fun i => !(Separator.fullRows c i)
  have hy : computes {tape halting} Y :=
    Separator.flip (Separator.full_rows_equiv_halting hd hc ht hm ps h).2
  have hY (j) : Y j = true ↔ μ.real {x | Path (unpack (c j)) x} ≠ 1 := by
    simp [Y, Separator.fullRows]
  have sub (j) (hj : endpointRows d c j = true) : Y j = true := by
    have : 0 < d := by omega
    rw [hY, (endpointRows_spec d c j).mp hj]
    exact (sub_lt_self _ (by positivity)).ne
  have hk (X : RealCode) (hl : ∀ i, endpointRows d c i = true → X i = true)
      (hu : ∀ i, X i = true → Y i = true) : computes {tape X} halting :=
    Separator.separator_computes_halting hd hc ht hm ps h
      (fun j hj => hl _ ((endpointRows_spec d c j).mpr hj))
      (fun j hj => (hY j).mp (hu _ hj))
  have mid : {j | endpointRows d c j ≠ true ∧ Y j = true} =
      {j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x} ∧
        μ.real {x | Path (unpack (c j)) x} < 1} := by
    ext j
    simp only [Set.mem_ofPred_eq, Ne, endpointRows_spec d c j, hY]
    exact and_congr ⟨fun hh => (hm j).lt_of_ne (Ne.symm hh), fun hh => hh.ne'⟩
      ⟨fun hh => measureReal_le_one.lt_of_ne hh, fun hh => hh.ne⟩
  rw [← mid, ← degrees (endpoint_rows_pi02 hd hc ht hm) hy sub hk]
  simp only [endpointRows, decide_eq_true_eq, hY]

end Positive_Trees
