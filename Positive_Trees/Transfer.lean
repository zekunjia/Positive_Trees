module

public import Positive_Trees.PrefixFamily

/-! The definition of `transfer` quantifies over all large suffix trees. For binary oracles,
`transfer_iff_covered` reduces membership to checking the finite masks at a single level. -/

@[expose] public section

namespace Positive_Trees.Packet.Program

open List Encodable Small

variable {O : Tapes} {e : Program O} {σ z : Word} {V : Set RealCode}
  {A : List Word} {n : ℕ} {T : Tree}

/-- Pruned suffix trees occupying at least three quarters of each level. -/
def Large (T : Tree) : Prop :=
  Closed T ∧ (∀ n, 3 * 2^n ≤ 4 * width T n) ∧
    ∀ s, T s → ∃ x, Path T x ∧ x ∈ cylinder s

def transfer (e : Program O) (σ : Word) : Family := fun V =>
  ∀ T, Large T → ∃ G, (∀ j, ∃ x, Path T x ∧ row G j = Translations.prepend σ x) ∧
    e.canonical G V

theorem transfer_upward (e : Program O) (σ : Word) : upward (e.transfer σ) := by
  intro V W hv hw sub h T ht
  obtain ⟨G, hg, hV⟩ := h T ht
  exact ⟨G, hg, canonical_upward e G V W hv hw sub hV⟩

def masks : List Word → List (List Word)
  | [] => [[]]
  | w :: L => masks L ++ (masks L).map (w :: ·)

theorem filter_mem_masks (L : List Word) (p : Word → Bool) : L.filter p ∈ masks L := by
  induction L with
  | nil => simp [masks]
  | cons w L ih =>
    cases h : p w with
    | false => simp [masks, h, ih]
    | true => simp [masks, h, ih]

theorem masks_subset {L : List Word} (h : A ∈ masks L) : A ⊆ L := by
  induction L generalizing A with
  | nil => simp [masks] at h; simp [h]
  | cons w L ih =>
    rcases mem_append.mp h with h | h
    · exact fun _ hu => mem_cons_of_mem _ (ih h hu)
    · obtain ⟨A, hA, rfl⟩ := mem_map.mp h
      exact cons_subset_cons _ (ih hA)

/-- The finite prefix closure of a mask. -/
def shadow (A : List Word) : Tree := fun v => ∃ w ∈ A, v <+: w

theorem shadow_closed (A : List Word) : Closed (shadow A) := by
  rintro _ _ hp ⟨w, hw, hp'⟩
  exact ⟨w, hw, hp.trans hp'⟩

def goodMask (A : List Word) (n : ℕ) : Prop :=
  ∀ m ∈ List.range (n+1), 3 * 2^m ≤ 4 * width (shadow A) m

def initialWords (n : ℕ) := (List.range (n+1)).flatMap Density.words

theorem mem_initialWords {w : Word} : w ∈ initialWords n ↔ w.length ≤ n := by
  simp [initialWords, Density.mem_words, Nat.lt_succ_iff]

/-- A finite tape prefix can be realized on the mask. -/
def fits (σ z : Word) (A : List Word) : Prop :=
  ∀ j ∈ List.range z.length, ∃ u ∈ A, ∀ i ∈ List.range z.length,
    Nat.pair j i < z.length → z.getD (Nat.pair j i) false = (σ ++ u).getD i false

def covered (e : Program O) (σ : Word) (V : Set RealCode) (n : ℕ) : Prop :=
  ∀ A ∈ masks (Density.words n), goodMask A n →
    ∃ z ∈ initialWords n, fits σ z A ∧ e.box z V

theorem width_congr {S T : Tree} (h : ∀ s, s.length = n → (S s ↔ T s)) :
    width S n = width T n := by
  rw [← card_levelWords, ← card_levelWords]
  congr 1
  ext s
  rw [mem_levelWords, mem_levelWords]
  exact ⟨fun hs => ⟨(h s hs.2).mp hs.1, hs.2⟩, fun hs => ⟨(h s hs.2).mpr hs.1, hs.2⟩⟩

theorem Large.mask (hT : Large T) [DecidablePred T] (n : ℕ) :
    goodMask ((Density.words n).filter T) n := by
  intro m hm
  refine (hT.2.1 m).trans_eq (congrArg (4 * ·) (width_congr ?_))
  intro s hs
  constructor
  · intro ht
    obtain ⟨x, hx, he⟩ := hT.2.2 s ht
    have hp := seg_mono x (show s.length ≤ n by have := List.mem_range.mp hm; omega)
    rw [show seg x s.length = s from he] at hp
    exact ⟨seg x n, by simp [Density.mem_words, hx n], hp⟩
  · rintro ⟨w, hw, hp⟩
    exact hT.1 hp (of_decide_eq_true (List.mem_filter.mp hw).2)

private theorem read_seg {x : RealCode} {u : Word} {i m : ℕ}
    (hp : seg x m <+: u) (hi : i < m) : u.getD i false = x i := by
  have hi' : i < (seg x m).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi'.trans_le hp.length_le)]
  exact (hp.getElem hi').symm.trans (seg_get hi)

private theorem read_prepend {x : RealCode} {u : Word} {i m : ℕ}
    (σ : Word) (hp : seg x m <+: u) (hi : i < m) :
    (σ ++ u).getD i false = Translations.prepend σ x i := by
  apply read_seg (m := σ.length + m) _ (by omega)
  rw [Translations.seg_prepend]
  obtain ⟨v, rfl⟩ := hp
  exact ⟨v, by simp⟩

private theorem realize (hT : Large T) [DecidablePred T]
    (hz : z.length ≤ n) (hf : fits σ z ((Density.words n).filter T)) :
    ∃ G, (∀ j, ∃ x, Path T x ∧ row G j = Translations.prepend σ x) ∧
      seg G z.length = z := by
  have poss (j : ℕ) : ∃ x, Path T x ∧ ∀ i, Nat.pair j i < z.length →
      z.getD (Nat.pair j i) false = Translations.prepend σ x i := by
    by_cases hj : j < z.length
    · obtain ⟨u, hu, hex⟩ := hf j (List.mem_range.mpr hj)
      have h := List.mem_filter.mp hu
      obtain ⟨x, hx, he⟩ := hT.2.2 u (of_decide_eq_true h.2)
      refine ⟨x, hx, fun i hi => ?_⟩
      have hil := (Nat.right_le_pair j i).trans_lt hi
      have hp : seg x u.length <+: u := by rw [show seg x u.length = u from he]
      exact (hex i (List.mem_range.mpr hil) hi).trans
        (read_prepend σ hp (by rw [(Density.mem_words _ _).mp h.1]; omega))
    · have pos : Positive T := ⟨2, fun m => by
        change 2^m ≤ 4 * width T m
        have := hT.2.1 m
        omega⟩
      obtain ⟨x, hx⟩ := infinite_path hT.1 pos.infinite
      exact ⟨x, hx, fun i hi => (hj ((Nat.left_le_pair j i).trans_lt hi)).elim⟩
  choose x hx hread using poss
  let G : RealCode := fun k => Translations.prepend σ (x k.unpair.1) k.unpair.2
  refine ⟨G, fun j => ⟨x j, hx j, funext fun i => by simp [row, G]⟩,
    List.ext_getElem (seg_length _ _) ?_⟩
  intro k _ hk
  have hr := hread k.unpair.1 k.unpair.2 (by simpa using hk)
  rw [Nat.pair_unpair, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hr
  exact (seg_get hk).trans hr.symm

theorem covered_transfer (hr : RealTapes O) (h : e.covered σ V n) : e.transfer σ V := by
  classical
  intro T hT
  obtain ⟨z, hz, hf, box⟩ := h _ (filter_mem_masks _ T) (hT.mask n)
  obtain ⟨G, hg, he⟩ := realize hT (mem_initialWords.mp hz) hf
  exact ⟨G, hg, box_sound hr he box⟩

/-- A diagonal limit, with arbitrarily late agreement on all words up to
any prescribed depth. We use the binary path lemma on membership codes. -/
theorem diagonal_tree (S : ℕ → Tree) :
    ∃ T : Tree, ∀ d, ∃ m ≥ d, ∀ w, w.length ≤ d → (T w ↔ S m w) := by
  classical
  let u (n : ℕ) : RealCode := fun i => decide (S n ((decode i).getD []))
  let R : Tree := fun s => ∃ m ≥ s.length, seg (u m) s.length = s
  have cl : Closed R := by
    rintro s t hp ⟨m, hm, he⟩
    refine ⟨m, hp.length_le.trans hm, ?_⟩
    rw [← seg_take (u m) hp.length_le, he, ← List.prefix_iff_eq_take.mp hp]
  have inf : InfiniteTree R := by
    intro n
    exact ⟨seg (u n) n, ⟨n, by simp, by simp⟩, seg_length _ _⟩
  obtain ⟨x, hx⟩ := infinite_path cl inf
  refine ⟨unpack x, fun d => ?_⟩
  let b := (initialWords d).toFinset.sup encode
  obtain ⟨m, hm, he⟩ := hx (max d (b+1))
  rw [seg_length] at hm he
  refine ⟨m, (le_max_left _ _).trans hm, fun w hw => ?_⟩
  have bound : encode w ≤ b :=
    Finset.le_sup (f := encode) (List.mem_toFinset.mpr (mem_initialWords.mpr hw))
  have bit := seg_eq_iff.mp he (encode w) (by omega)
  simp [unpack, ← bit, u, encodek]

theorem limit_large {A : ℕ → List Word} (ha : ∀ n, A n ∈ masks (Density.words n))
    (hg : ∀ n, goodMask (A n) n)
    (h : ∀ d, ∃ m ≥ d, ∀ w, w.length ≤ d → (T w ↔ shadow (A m) w)) :
    Large T := by
  classical
  have cl : Closed T := by
    intro s t hp ht
    obtain ⟨m, _, eq⟩ := h t.length
    exact (eq s hp.length_le).mpr (shadow_closed _ hp ((eq t le_rfl).mp ht))
  refine ⟨cl, fun n => ?_, fun s hs => ?_⟩
  · obtain ⟨m, hm, eq⟩ := h n
    rw [width_congr (S := T) (T := shadow (A m)) (fun s hs => eq s hs.le)]
    exact hg m n (List.mem_range.mpr (by omega))
  · have step (t : Word) (ht : T t) : ∃ w, T w ∧ t <+: w ∧ t.length < w.length := by
      obtain ⟨m, hm, eq⟩ := h (t.length + 1)
      obtain ⟨w, hw, hp⟩ := (eq t (by omega)).mp ht
      have hl := (Density.mem_words _ _).mp (masks_subset (ha m) hw)
      let v := w.take (t.length+1)
      have hv : v.length = t.length+1 := by simp [v, hl, Nat.min_eq_left hm]
      have hv' : v <+: w := take_prefix _ _
      refine ⟨v, (eq v hv.le).mpr ⟨w, hw, hv'⟩, ?_, by omega⟩
      rcases prefix_or_prefix_of_prefix hp hv' with p | p
      · exact p
      · have := p.length_le
        omega
    choose! f hf using step
    obtain ⟨hx, he⟩ := chain_limit cl hs hf
    exact ⟨_, hx, (he 0).symm⟩

theorem transfer_iff_covered (hr : RealTapes O) (e : Program O) (σ : Word)
    (V : Set RealCode) : e.transfer σ V ↔ ∃ n, e.covered σ V n := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, hc⟩ => covered_transfer hr hc⟩
  by_contra! fail
  unfold covered at fail
  push Not at fail
  choose A ha hg bad using fail
  obtain ⟨T, hp⟩ := diagonal_tree (fun n => shadow (A n))
  obtain ⟨G, rows, canon⟩ := h T (limit_large ha hg hp)
  obtain ⟨n, hn⟩ := (canonical_box_iff hr _ _ _).mp canon
  obtain ⟨m, hm, eq⟩ := hp n
  refine bad m (seg G n) (mem_initialWords.mpr (by simpa)) ?_ hn
  intro j _
  obtain ⟨x, hx, he⟩ := rows j
  obtain ⟨w, hw, hpre⟩ := (eq (seg x n) (seg_length _ _).le).mp (hx n)
  refine ⟨w, hw, fun i hi hlt => ?_⟩
  rw [seg_length] at hlt
  have hil := (Nat.right_le_pair j i).trans_lt hlt
  rw [read_seg (prefix_refl _) hlt, read_prepend σ hpre hil]
  exact congrFun he i

end Positive_Trees.Packet.Program
