module

public import Positive_Trees.ProfileBounds

public section

namespace Positive_Trees

private theorem jump_modulus :
    ∃ b, Total {tape (oracleJump halting)} b ∧
      ∀ {O : Tapes} {y : ℕ → ℕ}, computes O halting → Total O y →
        (∀ i, b i ≤ y i) → computes O (oracleJump halting) := by
  let J := oracleJump halting
  obtain ⟨f, hf, hs⟩ := pi02_forall jump_complement_pi02
  have h (i) : J i = true ↔ ∃ k, f (Nat.pair i k) = 0 := by
    simpa [J] using not_congr (hs i)
  let test (p : ℕ) := if J p.unpair.1 then f p else 0
  have ht : Total {tape J} test := by
    have a : Total {tape J} (fun n => (J n).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 1 then p.unpair.2 else 0) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 1))
        (Primrec.snd.comp .unpair) (.const 0)
    have h' : Total {tape J} f := lift_computation (jump_computes halting) hf
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((a.comp .left).pair h'))
    intro p
    simp [test]
  have ex (i : ℕ) : ∃ k, test (Nat.pair i k) = 0 := by
    cases hi : J i
    · exact ⟨0, by simp [test, hi]⟩
    · simpa [test, hi] using (h i).mp hi
  let b (i) := Nat.find (ex i)
  refine ⟨b, Total.least ht ex, ?_⟩
  intro O y hk hy hle
  let check (p : ℕ) := if y p.unpair.1 < p.unpair.2 then 0 else f p
  have hc : Total O check := by
    have hp : Primrec (fun p : ℕ => if p.unpair.1.unpair.1 < p.unpair.1.unpair.2
        then 0 else p.unpair.2) := by
      have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      exact Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp l) (Primrec.snd.comp l))
        (.const 0) (Primrec.snd.comp .unpair)
    have hf' : Total O f := lift_computation hk hf
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (((hy.comp .left).pair .right).pair hf'))
    intro p
    simp [check]
  have hit (i : ℕ) : ∃ k, check (Nat.pair i k) = 0 := ⟨y i + 1, by simp [check]⟩
  let v (i) := Nat.find (hit i)
  have eq (i) : J i = true ↔ v i ≤ y i := by
    constructor
    · intro hi
      have he : f (Nat.pair i (b i)) = 0 := by
        simpa [test, hi, b] using Nat.find_spec (ex i)
      exact (Nat.find_min' (hit i) (m := b i) (by simp [check, he])).trans (hle i)
    · intro hi
      refine (h i).mpr ⟨v i, ?_⟩
      have hx : check (Nat.pair i (v i)) = 0 := Nat.find_spec (hit i)
      simpa [check, not_lt.mpr hi] using hx
  have hp : Primrec (fun p : ℕ => if p.unpair.1 ≤ p.unpair.2 then 1 else 0) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
      (.const 1) (.const 0)
  have hv : Total O v := Total.least hc hit
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (hv.pair hy))
  intro i
  change _ = Part.some (J i).toNat
  cases hi : J i <;> simp [← eq, hi]

private theorem next_member {D : RealCode} (hinf : {i | D i = true}.Infinite) :
    ∃ g, Total {tape D} g ∧ (∀ i, i < g i) ∧ (∀ i, D (g i) = true) ∧
      ∀ i k, i < k → D k = true → g i ≤ k := by
  let t (p : ℕ) := if p.unpair.1 < p.unpair.2 ∧ D p.unpair.2 = true then 0 else 1
  have ht : Total {tape D} t := by
    have a : Total {tape D} (fun n => (D n).toNat) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    have hp : Primrec (fun p : ℕ => if p.unpair.1.unpair.1 < p.unpair.1.unpair.2 ∧
        p.unpair.2 = 1 then 0 else 1) := by
      have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
      exact Primrec.ite ((Primrec.nat_lt.comp (Primrec.fst.comp l) (Primrec.snd.comp l)).and
        (Primrec.eq.comp (Primrec.snd.comp .unpair) (.const 1))) (.const 0) (.const 1)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((Total.prim .id).pair (a.comp .right)))
    intro p
    simp [t]
  have ex (i : ℕ) : ∃ k, t (Nat.pair i k) = 0 := by
    obtain ⟨k, hk, hlt⟩ := hinf.exists_notMem_finset (Finset.range (i+1))
    have hi : i < k := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hlt))
    exact ⟨k, by simp [t, hi, show D k = true from hk]⟩
  have hs (i) : i < Nat.find (ex i) ∧ D (Nat.find (ex i)) = true := by
    simpa [t] using Nat.find_spec (ex i)
  exact ⟨_, Total.least ht ex, fun i => (hs i).1, fun i => (hs i).2,
    fun i k hi hk => Nat.find_min' _ (by simp [t, hi, hk])⟩

private theorem tail_range {y : ℕ → ℕ} (hy : StrictMono y) (hz : y 0 = 0)
    {O : Tapes} (ht : Total O y) :
    ∃ Y : RealCode, computes O Y ∧ Total {tape Y} y ∧
      ∀ i, Y i = true → ∃ n, i = y (n+1) := by
  classical
  let Y : RealCode := fun i => decide (∃ n, i = y (n+1))
  have spec (i) : Y i = true ↔ ∃ n, i = y (n+1) := by simp [Y]
  have hi : {i | Y i = true}.Infinite := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (hy.injective.comp Nat.succ_injective))
    rintro _ ⟨n, rfl⟩
    exact (spec _).mpr ⟨n, rfl⟩
  refine ⟨Y, ?_, ?_, fun i => (spec i).mp⟩
  · let t (p : ℕ) := p.unpair.1 - y (p.unpair.2+1)
    have h : Total O t := by
      have hp : Primrec (fun p : ℕ => p.unpair.1 - p.unpair.2) :=
        Primrec.nat_sub.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)
      apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
        (Total.left.pair (ht.comp ((Total.prim .succ).comp .right))))
      intro p
      simp [t]
    have ex (i : ℕ) : ∃ j, t (Nat.pair i j) = 0 := by
      refine ⟨i, ?_⟩
      simpa [t, Nat.sub_eq_zero_iff_le] using hy.le_apply.trans (hy (Nat.lt_succ_self i)).le
    let v (i) := Nat.find (ex i)
    have hv : Total O v := Total.least h ex
    have eq (i) : Y i = true ↔ y (v i + 1) = i := by
      rw [spec]
      refine ⟨?_, fun e => ⟨_, e.symm⟩⟩
      rintro ⟨n, rfl⟩
      have hl : v (y (n+1)) ≤ n := Nat.find_min' _ (by simp [t])
      refine le_antisymm (hy.monotone (Nat.succ_le_succ hl)) ?_
      simpa [v, t, Nat.sub_eq_zero_iff_le] using Nat.find_spec (ex (y (n+1)))
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = p.unpair.2 then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
        (.const 1) (.const 0)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
      ((ht.comp ((Total.prim .succ).comp hv)).pair (.prim .id)))
    intro i
    cases hh : Y i <;> simp [tape, ← eq, hh]
  · obtain ⟨g, hg, hlt, hmem, hmin⟩ := next_member hi
    have eq (n) : g (y n) = y (n+1) := by
      apply le_antisymm (hmin _ _ (hy (Nat.lt_succ_self n)) ((spec _).mpr ⟨n, rfl⟩))
      obtain ⟨k, hk⟩ := (spec _).mp (hmem (y n))
      have hl := hy.lt_iff_lt.mp ((hlt (y n)).trans_eq hk)
      rw [hk]
      exact hy.monotone hl
    have hg' (n) : g^[n] 0 = y n := by
      induction n with
      | zero => exact hz.symm
      | succ n ih => rw [Function.iterate_succ_apply', ih, eq]
    apply Nat.RecursiveIn.of_eq (hg.iterate.comp ((Total.const 0).pair (.prim .id)))
    intro n
    simp [hg']

private theorem recursive_seq {O : Tapes} {f : ℕ → ℕ} (hf : Total O f)
    {y : ℕ → ℕ} (hz : y 0 = 0) (hs : ∀ i, y (i+1) = f (Nat.pair i (y i))) :
    Total O y := by
  have hy : Total O (fun p => y p.unpair.2) := by
    apply (Nat.RecursiveIn.prec (Total.const 0) (hf.comp .right)).of_eq
    intro p
    simp only
    generalize p.unpair = q
    obtain ⟨j, n⟩ := q
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      simp only [Part.bind_eq_bind, Nat.unpair_pair] at ih
      simp [ih, hs]
  apply Nat.RecursiveIn.of_eq (hy.comp ((Total.const 0).pair (.prim .id)))
  intro i
  simp

private theorem total_sum {O : Tapes} {f g : ℕ → ℕ} (hf : Total O f) (hg : Total O g) :
    Total O (fun n => f n + g n) := by
  have hp : Primrec (fun p : ℕ => p.unpair.1 + p.unpair.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair)
  apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp (hf.pair hg))
  intro i
  simp

private theorem seq_total {A : RealCode} {g b y : ℕ → ℕ} (hg : Total {tape A} g)
    (hb : Total {tape A} b) (hz : y 0 = 0)
    (hs : ∀ n, y (n+1) = if A n then g (g (y n + b n)) else g (y n + b n)) :
    Total {tape A} y := by
  let z (p : ℕ) := g (p.unpair.2 + b p.unpair.1)
  let f (p : ℕ) := if A p.unpair.1 then g (z p) else z p
  have ha : Total {tape A} (fun n => (A n).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have ht : Total {tape A} z := hg.comp (total_sum .right (hb.comp .left))
  have hf : Total {tape A} f := by
    have hp : Primrec (fun p : ℕ => if p.unpair.1 = 1 then p.unpair.2.unpair.1
        else p.unpair.2.unpair.2) := by
      have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
      exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .unpair) (.const 1))
        (Primrec.fst.comp r) (Primrec.snd.comp r)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp
      ((ha.comp .left).pair ((hg.comp ht).pair ht)))
    intro p
    simp [f]
  exact recursive_seq hf hz (fun n => by simp [f, z, hs])

/-- Subsets of any infinite set computable in the second jump give, after
adjoining the halting set, all degrees above or equal to the second jump. -/
theorem infinite_profile {D : RealCode} (hd : computes {tape (oracleJump halting)} D)
    (hi : {i | D i = true}.Infinite) {A : RealCode} (ha : computes {tape A} (oracleJump halting)) :
    profile D A := by
  obtain ⟨b, hb, hmod⟩ := jump_modulus
  obtain ⟨g, hg, hlt, hmem, _⟩ := next_member hi
  let y (n : ℕ) : ℕ := Nat.rec 0 (fun i v =>
    if A i then g (g (v + b i)) else g (v + b i)) n
  have hs (n) : y (n+1) = if A n then g (g (y n + b n)) else g (y n + b n) := rfl
  have hl (n) : y n + b n < y (n+1) := by
    rw [hs]
    split
    · exact (hlt _).trans (hlt _)
    · exact hlt _
  have hmono : StrictMono y := strictMono_nat_of_lt_succ fun n =>
    (Nat.le_add_right _ _).trans_lt (hl n)
  have ht : Total {tape A} y := seq_total (lift_computation (lift_computation ha hd) hg)
    (lift_computation ha hb) rfl hs
  obtain ⟨Y, hy, hr, hrange⟩ := tail_range hmono rfl ht
  refine ⟨Y, ?_, ?_, computes_merge (lift_computation ha (jump_computes halting)) hy⟩
  · intro i hi
    obtain ⟨n, rfl⟩ := hrange i hi
    rw [hs]
    split <;> exact hmem _
  · let O : Tapes := {tape (merge halting Y)}
    have hY : Total O y := lift_computation (merge_right _ _) hr
    have hu : Total O (fun n => y (n+1)) := hY.comp (.prim .succ)
    have hj : computes O (oracleJump halting) :=
      hmod (merge_left _ _) hu fun n => (Nat.le_add_left _ _).trans (hl n).le
    have hG : Total O g := lift_computation (lift_computation hj hd) hg
    have hB : Total O b := lift_computation hj hb
    have hp : Primrec (fun p : ℕ => if p.unpair.1 < p.unpair.2 then 1 else 0) :=
      Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
        (.const 1) (.const 0)
    apply Nat.RecursiveIn.of_eq ((Total.prim hp).comp ((hG.comp (total_sum hY hB)).pair hu))
    intro i
    cases e : A i <;> simp [tape, hs, e, hlt]

open Fair

/-- Infinitely many nonfull nonsaturated rows guarantee the halting degree
and the whole upper cone of the second jump among the separator degrees. -/
theorem infinite_free_spectrum {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode}
    (hc : Computable₂ c) (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x})
    (ps : List (Packet.Program ∅)) (h : ∀ y : RealCode,
      (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p)
    (hi : {i | (!(Separator.fullRows c i) && !(saturatedRows d c i)) = true}.Infinite)
    {A : RealCode} (ha : SameDegree halting A ∨ computes {tape A} (oracleJump halting)) :
    sepSpectrum (saturatedRows d c) (fun i => !(Separator.fullRows c i)) A := by
  obtain ⟨D, hd, he, hs⟩ := profile_exists hd hc ht hm ps h
  rw [hs]
  exact ha.elim (profile_base D) (infinite_profile (pi02_le_jump hd) (he.mpr hi))

end Positive_Trees
