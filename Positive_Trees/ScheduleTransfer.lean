module

public import Positive_Trees.ScheduleRule
public import Positive_Trees.EffectiveTransfer

@[expose] public section

namespace Positive_Trees.Packet.Program

open List Small

variable {O : Tapes} {e : Program O} {σ z : Word} {V : Set RealCode}
  {b h k n : ℕ} {G : RealCode}

/-- The first `k` rows depart from row `k` at the prescribed intervals, and
the report is certified by the first `k` bits of the joined tape. -/
def planned (e : Program O) (σ : Word) (b h : ℕ) : Family := fun V =>
  ∀ T, Large T → ∃ G, (∀ j, ∃ x, Path T x ∧ row G j = Translations.prepend σ x) ∧
    ∃ k, (∀ i < k, departs b (h+i) (row G i) (row G k)) ∧ e.box (seg G k) V

theorem planned_upward (e : Program O) (σ : Word) (b h : ℕ) :
    upward (e.planned σ b h) := by
  intro V W _ _ sub hv T ht
  obtain ⟨G, hg, k, hk, hv⟩ := hv T ht
  exact ⟨G, hg, k, hk, box_upward sub hv⟩

/-- Bounds the tape locations read when checking the first `k` departures. -/
private def look (b h k : ℕ) := Nat.pair k (Comb.schedule b (h+k))

private theorem k_le_look (b h k : ℕ) : k ≤ look b h k := Nat.left_le_pair _ _

private def rowsMatch (z : Word) (i k m : ℕ) : Prop :=
  ∀ r ∈ List.range m, z.getD (Nat.pair i r) false = z.getD (Nat.pair k r) false

private def checkPlan (b h k : ℕ) (z : Word) : Prop :=
  look b h k ≤ z.length ∧ ∀ i ∈ List.range k,
    rowsMatch z i k (Comb.schedule b (h+i)) ∧
    ¬ rowsMatch z i k (Comb.schedule b (h+i+1))

private theorem checkPlan_iff (hz : seg G z.length = z) (hl : look b h k ≤ z.length) :
    checkPlan b h k z ↔ ∀ i < k, departs b (h+i) (row G i) (row G k) := by
  have mono : Monotone (Comb.schedule b) := fun _ _ le =>
    Nat.mul_le_mul (Nat.add_le_add_right le _) (Nat.add_le_add_right le _)
  have read (i j r : ℕ) (hi : i ≤ k) (hj : j ≤ h+k) (hr : r < Comb.schedule b j) :
      z.getD (Nat.pair i r) false = row G i r := by
    have le : Nat.pair i r ≤ Nat.pair k r :=
      (show StrictMono (fun a => Nat.pair a r) from fun _ _ => Nat.pair_lt_pair_left r).monotone hi
    exact read_seg (show seg G z.length <+: z by rw [hz])
      ((le.trans_lt (Nat.pair_lt_pair_right k (hr.trans_le (mono hj)))).trans_le hl)
  have eq (i j : ℕ) (hi : i < k) (hj : j ≤ h+k) :
      rowsMatch z i k (Comb.schedule b j) ↔
      seg (row G i) (Comb.schedule b j) = seg (row G k) (Comb.schedule b j) := by
    rw [seg_eq_iff]
    simp only [rowsMatch, List.mem_range]
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    rw [read i j r hi.le hj hr, read k j r le_rfl hj hr]
  simp only [checkPlan, hl, true_and, List.mem_range, departs]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [eq i _ hi (by omega : h+i ≤ h+k), eq i _ hi (by omega : h+i+1 ≤ h+k)]

private def hasPlan (e : Program O) (σ : Word) (b h : ℕ) (V : Set RealCode) (n : ℕ) : Prop :=
  ∀ A ∈ masks (Density.words n), goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ ∃ k ∈ List.range (z.length+1),
      checkPlan b h k z ∧ e.box (z.take k) V

private theorem planned_of_hasPlan (hp : e.hasPlan σ b h V n) : e.planned σ b h V := by
  classical
  intro T ht
  obtain ⟨z, hz, hf, k, hk, hc, hb⟩ := hp _ (filter_mem_masks _ T) (ht.mask n)
  obtain ⟨G, rows, he⟩ := realize ht (mem_initialWords.mp hz) hf
  refine ⟨G, rows, k, (checkPlan_iff he hc.1).mp hc, ?_⟩
  have le := Nat.le_of_lt_succ (List.mem_range.mp hk)
  rwa [← seg_take G le, he]

private theorem planned_iff (e : Program O) (σ : Word) (b h : ℕ)
    (V : Set RealCode) : e.planned σ b h V ↔ ∃ n, e.hasPlan σ b h V n := by
  classical
  refine ⟨fun hp => ?_, fun ⟨_, h⟩ => planned_of_hasPlan h⟩
  by_contra! fail
  unfold hasPlan at fail
  push Not at fail
  choose A ha hg bad using fail
  obtain ⟨T, ht⟩ := diagonal_tree (fun n => shadow (A n))
  obtain ⟨G, rows, k, hd, hb⟩ := hp T (limit_large ha hg ht)
  let n := look b h k
  obtain ⟨m, hm, eq⟩ := ht n
  have le : k ≤ n := k_le_look _ _ _
  have hl : look b h k ≤ (seg G n).length := (seg_length _ _).ge
  have hc := (checkPlan_iff (G := G) (by simp) hl).mpr hd
  refine bad m (seg G n) (mem_initialWords.mpr (by simpa)) ?_ k
    (List.mem_range.mpr (by simpa using Nat.lt_succ_of_le le)) hc (by rwa [seg_take G le])
  intro j _
  obtain ⟨x, hx, he⟩ := rows j
  obtain ⟨w, hw, hpre⟩ := (eq (seg x n) (seg_length _ _).le).mp (hx n)
  refine ⟨w, hw, fun i _ hlt => ?_⟩
  rw [seg_length] at hlt
  have hil := (Nat.right_le_pair j i).trans_lt hlt
  rw [read_seg (prefix_refl _) hlt, read_prepend σ hpre hil]
  exact congrFun he i

private theorem schedule_prim (b : ℕ) : Primrec (Comb.schedule b) :=
  Primrec.nat_mul.comp .succ (Primrec.nat_add.comp .id (.const b))

private theorem rowsMatch_prim {α : Type} [Primcodable α] {z : α → Word} {i k m : α → ℕ}
    (hz : Primrec z) (hi : Primrec i) (hk : Primrec k) (hm : Primrec m) :
    PrimrecPred (fun x => rowsMatch (z x) (i x) (k x) (m x)) := by
  have one : PrimrecRel (fun r (x : α) =>
      (z x).getD (Nat.pair (i x) r) false = (z x).getD (Nat.pair (k x) r) false) :=
    Primrec.eq.comp
      ((Primrec.list_getD false).comp (hz.comp .snd) (Primrec₂.natPair.comp (hi.comp .snd) .fst))
      ((Primrec.list_getD false).comp (hz.comp .snd) (Primrec₂.natPair.comp (hk.comp .snd) .fst))
  exact one.forall_mem_list.comp (Primrec.list_range.comp hm) .id

private theorem checkPlan_prim (b h : ℕ) : PrimrecRel (checkPlan b h) := by
  have index : Primrec (fun p : ℕ × ℕ × Word => h + p.1) :=
    Primrec.nat_add.comp (.const h) .fst
  have one : PrimrecRel (fun i (p : ℕ × Word) =>
      rowsMatch p.2 i p.1 (Comb.schedule b (h+i)) ∧
      ¬ rowsMatch p.2 i p.1 (Comb.schedule b (h+i+1))) :=
    (rowsMatch_prim (Primrec.snd.comp .snd) .fst (Primrec.fst.comp .snd)
      ((schedule_prim b).comp index)).and
    (rowsMatch_prim (Primrec.snd.comp .snd) .fst (Primrec.fst.comp .snd)
      ((schedule_prim b).comp (Primrec.succ.comp index))).not
  have l : Primrec (look b h) :=
    Primrec₂.natPair.comp .id ((schedule_prim b).comp (Primrec.nat_add.comp (.const h) .id))
  exact (Primrec.nat_le.comp (l.comp .fst) (Primrec.list_length.comp .snd)).and
    (one.forall_mem_list.comp (Primrec.list_range.comp .fst) .id)

private def planTest (e : Program O) (σ : Word) (b h : ℕ) (a : Trace) (n r o : ℕ) : Prop :=
  ∀ A ∈ masks (Density.words n), goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ ∃ k ∈ List.range (z.length+1),
      checkPlan b h k z ∧ e.printsPrefix o (z.take k) r a

private theorem planTest_prim (e : Program O) (σ : Word) (b h : ℕ)
    {α : Type} [Primcodable α] {a : α → Trace} {n r o : α → ℕ}
    (ha : Primrec a) (hn : Primrec n) (hr : Primrec r) (ho : Primrec o) :
    PrimrecPred (fun x => planTest e σ b h (a x) (n x) (r x) (o x)) := by
  have step : PrimrecRel (fun k (p : Word × α) =>
      checkPlan b h k p.1 ∧ e.printsPrefix (o p.2) (p.1.take k) (r p.2) (a p.2)) :=
    ((checkPlan_prim b h).comp .fst (Primrec.fst.comp .snd)).and
      (e.printsPrefix_prim (ho.comp (Primrec.snd.comp .snd))
        (Primrec.list_take.comp .fst (Primrec.fst.comp .snd))
        (hr.comp (Primrec.snd.comp .snd)) (ha.comp (Primrec.snd.comp .snd)))
  have cand : PrimrecRel (fun z : Word => fun p : List Word × α =>
      fits σ z p.1 ∧ ∃ k ∈ List.range (z.length+1),
        checkPlan b h k z ∧ e.printsPrefix (o p.2) (z.take k) (r p.2) (a p.2)) :=
    ((fits_prim σ).comp .fst (Primrec.fst.comp .snd)).and
      (step.exists_mem_list.comp (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.list_length.comp .fst)))
        (Primrec.pair .fst (Primrec.snd.comp .snd)))
  have one : PrimrecRel (fun A : List Word => fun x : α =>
      goodMask A (n x) → ∃ z ∈ initialWords (n x), fits σ z A ∧
        ∃ k ∈ List.range (z.length+1),
          checkPlan b h k z ∧ e.printsPrefix (o x) (z.take k) (r x) (a x)) :=
    impl_prim (goodMask_prim.comp .fst (hn.comp .snd))
      (cand.exists_mem_list.comp (initialWords_prim.comp (hn.comp .snd)) .id)
  exact one.forall_mem_list.comp (masks_prim.comp (words_prim.comp hn)) .id

private theorem planTest_iff (hr : RealTapes O) (e : Program O) (σ : Word) (b h : ℕ)
    (a : Trace) (n : ℕ) :
    e.hasPlan σ b h (region a) n ↔ ∃ r, planTest e σ b h a n r (e.snapshot r) := by
  let P (A : List Word) (r : ℕ) := goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ ∃ k ∈ List.range (z.length+1),
      checkPlan b h k z ∧ e.printsPrefix (e.snapshot r) (z.take k) r a
  have mono : ∀ A i j, i ≤ j → P A i → P A j := by
    intro A i j le hi ha
    obtain ⟨z, hz, hf, k, hk, hc, hp⟩ := hi ha
    exact ⟨z, hz, hf, k, hk, hc, printsPrefix_mono hr le (prefix_refl _) hp⟩
  constructor
  · intro hp
    apply uniform_stage (masks (Density.words n)) P mono
    intro A ha
    by_cases hg : goodMask A n
    · obtain ⟨z, hz, hf, k, hk, hc, hb⟩ := hp A ha hg
      obtain ⟨r, hw⟩ := (box_iff hr _ _ _).mp hb
      exact ⟨r, fun _ => ⟨z, hz, hf, k, hk, hc, hw⟩⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  · rintro ⟨r, hp⟩ A ha hg
    obtain ⟨z, hz, hf, k, hk, hc, hw⟩ := hp A ha hg
    exact ⟨z, hz, hf, k, hk, hc, (box_iff hr _ _ _).mpr ⟨r, hw⟩⟩

/-- Scheduled transfers of box reports are enumerable relative to the old tapes. -/
theorem planned_enumerable (hr : RealTapes O) (e : Program O) (σ : Word) (b h : ℕ) :
    enumerable O (e.planned σ b h) :=
  enumerable_of_check hr e _ (planTest e σ b h) (planTest_prim e σ b h)
    (fun a _ => (planned_iff e σ b h _).trans (exists_congr (planTest_iff hr e σ b h a)))

end Positive_Trees.Packet.Program
