module

public import Positive_Trees.CodingSlots
public import Positive_Trees.JointDegrees
public import Positive_Trees.JumpComplexity
public import Positive_Trees.FullRows

public section

namespace Positive_Trees.BoundedUse

open Fair Sharp Joint MeasureTheory

private def stable (n s : ℕ) : Prop :=
  ∀ i ≤ n, halting i = true → haltSeen i s = true

private theorem seen_mono {i s t : ℕ} (hle : s ≤ t) (h : haltSeen i s = true) :
    haltSeen i t = true := by
  simp only [haltSeen, decide_eq_true_eq, Option.ne_none_iff_exists'] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨v, Nat.Partrec.Code.evaln_mono hle (x := v) hv⟩

private theorem exists_stable (n : ℕ) : ∃ s, stable n s := by
  have h (i) : ∃ s, halting i = true → haltSeen i s = true := by
    by_cases hi : halting i = true
    · obtain ⟨s, hs⟩ := (halting_seen_iff i).mp hi
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose s hs using h
  refine ⟨(Finset.range (n+1)).sup s, fun i hi hu => ?_⟩
  exact seen_mono (Finset.le_sup (f := s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (hs i hu)

open scoped Classical in
private noncomputable def modulus (n : ℕ) := Nat.find (exists_stable n)

private noncomputable def code (n : ℕ) := Nat.pair n (modulus n)

private theorem code_mono : StrictMono code := by
  classical
  intro m n h
  have le : modulus m ≤ modulus n :=
    Nat.find_min' (exists_stable m) (fun i hi =>
      Nat.find_spec (exists_stable n) i (hi.trans h.le))
  have mono : StrictMono (Nat.pair n) := fun _ _ => Nat.pair_lt_pair_right n
  exact (Nat.pair_lt_pair_left _ h).trans_le (mono.monotone le)

private theorem unbounded {b : ℕ → ℕ} (hb : Computable b) (h : ∀ i, code i ≤ b i) :
    False := by
  classical
  have he (i) : halting i = haltSeen i (b i) := by
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun hi => ?_, fun hs => (halting_seen_iff i).mpr ⟨_, hs⟩⟩
    exact seen_mono ((Nat.right_le_pair _ _).trans (h i))
      (Nat.find_spec (exists_stable i) i le_rfl hi)
  apply halting_not_computable
  have hf : Computable (fun i => (haltSeen i (b i)).toNat) :=
    (Primrec.dom_bool Bool.toNat).to_comp.comp (haltSeen_prim.to_comp.comp .id hb)
  apply Nat.RecursiveIn.of_eq (Partrec.nat_iff.mp hf.partrec).recursiveIn
  intro i
  simp [tape, he]

private def bad (n s p : ℕ) : Prop :=
  p.unpair.1 ≤ n ∧ haltSeen p.unpair.1 p.unpair.2 = true ∧ haltSeen p.unpair.1 s ≠ true

private theorem bad_prim {α : Type} [Primcodable α] {n s p : α → ℕ}
    (hn : Primrec n) (hs : Primrec s) (hp : Primrec p) :
    PrimrecPred (fun a => bad (n a) (s a) (p a)) := by
  have h := Primrec.fst.comp (Primrec.unpair.comp hp)
  exact (Primrec.nat_le.comp h hn).and
    ((Primrec.eq.comp (haltSeen_prim.comp h (Primrec.snd.comp (Primrec.unpair.comp hp)))
      (.const true)).and (Primrec.eq.comp (haltSeen_prim.comp h hs) (.const true)).not)

private theorem stable_iff (n s : ℕ) : stable n s ↔ ∀ p, ¬bad n s p := by
  constructor
  · rintro h p ⟨hi, ht, hs⟩
    exact hs (h _ hi ((halting_seen_iff _).mpr ⟨_, ht⟩))
  · intro h i hi hh
    obtain ⟨t, ht⟩ := (halting_seen_iff i).mp hh
    by_contra hs
    exact h (Nat.pair i t) (by simpa [bad] using And.intro hi (And.intro ht hs))

private theorem code_iff (n s : ℕ) : Nat.pair n s ∉ Set.range code ↔
    ∀ p, ∃ q, bad n s q ∨ (0 < s ∧ ¬bad n (s-1) p) := by
  classical
  constructor
  · intro h p
    by_cases hs : stable n s
    · have lt : modulus n < s := (Nat.find_min' (exists_stable n) hs).lt_of_ne
        (fun he => h ⟨n, congrArg (Nat.pair n) he⟩)
      refine ⟨0, Or.inr ⟨by omega, (stable_iff n (s-1)).mp ?_ p⟩⟩
      intro i hi hh
      exact seen_mono (show modulus n ≤ s-1 by omega)
        (Nat.find_spec (exists_stable n) i hi hh)
    · rw [stable_iff] at hs
      push Not at hs
      obtain ⟨q, hq⟩ := hs
      exact ⟨q, .inl hq⟩
  · rintro h ⟨m, he⟩
    have eq := congrArg Nat.unpair he
    simp only [code, Nat.unpair_pair, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have hall := (stable_iff m (modulus m)).mp (Nat.find_spec (exists_stable m))
    have hprev (p) : 0 < modulus m ∧ ¬bad m (modulus m-1) p := by
      obtain ⟨q, hq⟩ := h p
      exact hq.resolve_left (hall q)
    have lt : modulus m - 1 < modulus m := Nat.sub_lt (hprev 0).1 (by decide)
    exact Nat.find_min (exists_stable m) lt
      ((stable_iff _ _).mpr fun p => (hprev p).2)

open scoped Classical in
private theorem code_complement : IsPi02 (fun i => decide (i ∉ Set.range code)) := by
  refine ⟨fun i p q => decide (bad i.unpair.1 i.unpair.2 q ∨
    (0 < i.unpair.2 ∧ ¬bad i.unpair.1 (i.unpair.2-1) p)), ?_, fun i => ?_⟩
  · have n : Primrec (fun z : ℕ × ℕ × ℕ => z.1.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp .fst)
    have s : Primrec (fun z : ℕ × ℕ × ℕ => z.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp .fst)
    exact ((bad_prim n s (Primrec.snd.comp .snd)).or ((Primrec.nat_lt.comp (.const 0) s).and
      (bad_prim n (Primrec.nat_sub.comp s (.const 1))
        (Primrec.fst.comp .snd)).not)).decide.to_comp
  · simpa only [Nat.pair_unpair, decide_eq_true_eq] using code_iff i.unpair.1 i.unpair.2

private theorem no_slots {E N : RealCode}
    (h : ∀ i, N i = true → E i ≠ true → ∃ n, i = 2 * code n + 1) :
    ¬ ∃ W : RealCode, (∀ i, W i = true → N i = true ∧ E i ≠ true) ∧
      ∃ b : ℕ → ℕ, Computable b ∧
        ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n := by
  rintro ⟨W, hs, b, hb, hw⟩
  choose p hp hW hr using hw
  have hpmono : StrictMono p := by
    intro i j hij
    by_contra! hji
    obtain ⟨w, he⟩ := seg_mono W hji
    have le : ((seg W (p j)).filter id).length ≤ ((seg W (p i)).filter id).length := by
      rw [← he, List.filter_append, List.length_append]
      omega
    rw [hr, hr] at le
    omega
  choose g hg using fun i => h _ (hs _ (hW i)).1 (hs _ (hW i)).2
  have hgmono : StrictMono g := by
    intro i j hij
    have lt := hpmono hij
    rw [hg, hg] at lt
    apply code_mono.lt_iff_lt.mp
    omega
  apply unbounded hb
  intro i
  have le := code_mono.monotone (hgmono.le_apply (x := i))
  have lt := hp i
  rw [hg] at lt
  omega

private theorem odd_rows (r : ℕ) :
    ∃ b : ℕ → RealCode, Computable₂ b ∧ (∀ j, Closed (unpack (b j))) ∧
      (∀ j, 1 - 1 / ((2^(r+1) : ℕ) : ℝ) ≤ μ.real {x | Path (unpack (b j)) x}) ∧
      (∀ j, μ.real {x | Path (unpack (b j)) x} = 1 - 1 / ((2^(r+1) : ℕ) : ℝ) ↔
        j ∉ Set.range code) ∧ (∀ j, μ.real {x | Path (unpack (b j)) x} ≠ 1) := by
  classical
  obtain ⟨a, ha⟩ := pi02_eval code_complement
  let b (i k : ℕ) := decide (rowTree a r i (fun _ => false) (Search.word k))
  have h : Primrec₂ (fun _ _ : ℕ => false) := Primrec.const false
  have hb : Computable₂ b :=
    ((row_prim a r h).comp .fst (Search.pr_word.comp .snd)).decide.to_comp
  have eq (i) : unpack (b i) = rowTree a r i (fun _ => false) := by
    funext w
    simp [unpack, b]
  refine ⟨b, hb, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [eq]
    exact row_closed _ _ _ _
  · rw [eq]
    exact (row_mass _ _ _ _).1
  · rw [eq, (row_mass _ _ _ _).2]
    simpa only [coded, decide_eq_true_eq] using (ha j).symm
  · rw [eq, Ne, full_iff]
    intro hall
    exact (hall (slot r false 0)).2 0 (by simp [slot]) (List.prefix_refl _)

/-- There can be infinitely many strictly intermediate rows but no infinite
subset of them whose increasing enumeration has a computable upper bound. -/
theorem sparse_rows {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      {j | 1 - 1 / (d : ℝ) < μ.real {x | Path (unpack (c j)) x} ∧
        μ.real {x | Path (unpack (c j)) x} < 1}.Infinite ∧
      (¬ ∃ W : RealCode, (∀ i, W i = true →
        (!(Separator.fullRows c i)) = true ∧ endpointRows d c i ≠ true) ∧
        ∃ b : ℕ → ℕ, Computable b ∧
          ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n) ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  cases r with
  | zero => simp at hd
  | succ r =>
    obtain ⟨b, hb, ht, hm, hE, hN⟩ := odd_rows r
    obtain ⟨c, hc, ht', hm', he, ho⟩ := interleave_blocks (r+1) hb ht hm
    refine ⟨c, hc, ht', hm', ?_, no_slots ?_, even_extractor (r+1) he⟩
    · have mono : StrictMono (fun n => 2 * code n + 1) := by
        intro i j hij
        exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left (code_mono hij) (by decide))
      apply (Set.infinite_range_of_injective mono.injective).mono
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, ho]
      exact ⟨(hm _).lt_of_ne (fun e => (hE _).mp e.symm ⟨n, rfl⟩),
        measureReal_le_one.lt_of_ne (hN _)⟩
    · intro j hn hx
      simp only [Separator.fullRows, Bool.not_eq_true', decide_eq_false_iff_not] at hn
      rw [Ne, endpointRows_spec] at hx
      by_cases hh : j % 2 = 0
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
        rw [he] at hn hx
        rw [block_measure] at hx
        have hall : {x | Path (unpack (DNCFamily.codes (r+1) i)) x} = Set.univ := by
          apply Set.eq_univ_of_forall
          intro x
          exact (DNCFamily.path_iff _ _ _).mpr fun hv =>
            hx ⟨_, DNCFamily.block_lt x _, hv⟩
        exact (hn (by rw [hall, probReal_univ])).elim
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
        rw [ho, hE, not_not] at hx
        obtain ⟨n, rfl⟩ := hx
        exact ⟨n, rfl⟩

end Positive_Trees.BoundedUse
