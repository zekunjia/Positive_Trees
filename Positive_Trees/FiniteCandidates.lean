module

public import Positive_Trees.BinaryChoice
public import Positive_Trees.TableStage
public import Positive_Trees.FourWords
public import Positive_Trees.BlockCover

public section

namespace Positive_Trees

namespace DNCFamily

open Denumerable Encodable Nat.Partrec Nat.Partrec.Code

private abbrev Programs := List (Packet.Program ∅)

private def hit (m : ℕ) (ps : Programs) (i e : ℕ) (v : List ℕ) : Prop :=
  ∃ p ∈ ps, test m p e v = some i

private theorem hit_prim (m : ℕ) (ps : Programs) (i : ℕ) : PrimrecRel (hit m ps i) := by
  induction ps with
  | nil =>
    refine (Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)).primrecRel.of_eq ?_
    simp [hit]
  | cons p ps ih =>
    refine ((Primrec.eq.comp ((test_prim m p).comp .fst .snd) (.const (some i))).or
      (ih.comp .fst .snd)).primrecRel.of_eq ?_
    intro e v
    simp [hit]

/-- For each possible list of forbidden digits, some compatible word
makes a candidate return the specified value. -/
private def robust (m : ℕ) (ps : Programs) (w : List ℕ) (i e n : ℕ) : Prop :=
  ∀ b ∈ words n, ∃ v ∈ words n, fits w b v ∧ hit m ps i e v

private theorem robust_prim (m : ℕ) (ps : Programs) (w : List ℕ) (i : ℕ) :
    PrimrecRel (robust m ps w i) := by
  have step : PrimrecRel (fun v (a : List ℕ × ℕ × ℕ) =>
      fits w a.1 v ∧ hit m ps i a.2.1 v) :=
    (((fits_prim w).comp (Primrec.fst.comp .snd) .fst).and
      ((hit_prim m ps i).comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst)).primrecRel
  have hb : PrimrecRel (fun b (a : ℕ × ℕ) =>
      ∃ v ∈ words a.2, fits w b v ∧ hit m ps i a.1 v) :=
    (step.exists_mem_list.comp (words_prim.comp (Primrec.snd.comp .snd)) .id).primrecRel
  exact (hb.forall_mem_list.comp (words_prim.comp .snd) .id).primrecRel

open scoped Classical in
private noncomputable def scan (m : ℕ) (ps : Programs) (w : List ℕ) (e n : ℕ) : Option ℕ :=
  if robust m ps w 0 e n then some 0 else if robust m ps w 1 e n then some 1 else none

open scoped Classical in
private theorem scan_prim (m : ℕ) (ps : Programs) (w : List ℕ) : Primrec₂ (scan m ps w) :=
  (Primrec.ite ((robust_prim m ps w 0).comp .fst .snd) (.const (some 0))
    (Primrec.ite ((robust_prim m ps w 1).comp .fst .snd) (.const (some 1)) (.const none))).to₂

private abbrev diag (j : ℕ) := eval (ofNat Code j) j

private theorem diagonal_hit (m : ℕ) (ps : Programs) (w : List ℕ)
    (h : ∀ e, ∃ n, robust m ps w 0 e n ∨ robust m ps w 1 e n) :
    ∃ e i n, i ∈ diag e ∧ robust m ps w i e n := by
  have hp := Partrec.nat_iff.mp (Partrec.rfindOpt (scan_prim m ps w).to_comp)
  obtain ⟨c, hc⟩ := exists_code.mp hp
  obtain ⟨n, hn⟩ := h (encode c)
  have hd : (Nat.rfindOpt (scan m ps w (encode c))).Dom := by
    apply Nat.rfindOpt_dom.mpr
    refine ⟨n, ?_⟩
    unfold scan
    split
    · exact ⟨0, rfl⟩
    · simp only [hn.resolve_left (by assumption), ↓reduceIte]
      exact ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨l, hl⟩ := Nat.rfindOpt_spec hi
  refine ⟨encode c, i, l, ?_, ?_⟩
  · rwa [diag, ofNat_encode, hc]
  · unfold scan at hl
    split_ifs at hl <;> simp_all only [Option.mem_def, Option.some.injEq, reduceCtorEq]

private def front (g : ℕ → ℕ) (k : ℕ) := (List.range k).map g

@[simp] private theorem front_length (g : ℕ → ℕ) (k : ℕ) : (front g k).length = k := by
  simp [front]

private theorem digit_front (g : ℕ → ℕ) {j k : ℕ} (hj : j < k) :
    (front g k).getD j 0 = g j := by
  simp [front, List.getD_eq_getElem?_getD, hj]

private theorem front_mem {g : ℕ → ℕ} (hg : ∀ j, g j < 4) (k : ℕ) :
    front g k ∈ words k :=
  mem_words.mpr ⟨front_length _ _, fun j hj => by rw [digit_front g hj]; exact hg j⟩

open scoped Classical in
private noncomputable def ban (j : ℕ) : ℕ :=
  if h : ∃ v < 4, v ∈ diag j then h.choose else 0

private theorem ban_lt (j : ℕ) : ban j < 4 := by
  unfold ban
  split
  · exact (Exists.choose_spec (by assumption : ∃ v < 4, v ∈ diag j)).1
  · decide

private theorem avoid_ban {v j : ℕ} (hv : v < 4) (h : v ≠ ban j) : v ∉ diag j := by
  intro hi
  have hx : ∃ x < 4, x ∈ diag j := ⟨v, hv, hi⟩
  apply h
  unfold ban
  simp only [hx, ↓reduceDIte]
  exact Part.mem_unique hi hx.choose_spec.2

private theorem spare (a b c : ℕ) : ∃ v < 4, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  omega

private theorem compatible {g : ℕ → ℕ} (hg : FiniteDNC 4 g) (k : ℕ) (b c : List ℕ) :
    ∃ f, FiniteDNC 4 f ∧ (∀ j < k, f j = g j) ∧
      ∀ n, fits (front g k) b (front f n) ∧ fits (front g k) c (front f n) := by
  choose d hd hb hc ha using fun j => spare (b.getD j 0) (c.getD j 0) (ban j)
  let f := fun j => if j < k then g j else d j
  have hf : FiniteDNC 4 f := by
    constructor
    · intro j
      unfold f
      split
      · exact hg.1 j
      · exact hd j
    · intro j
      unfold f
      split
      · exact hg.2 j
      · exact avoid_ban (hd j) (ha j)
  refine ⟨f, hf, fun j hj => by simp [f, hj], fun n => ?_⟩
  have hh (a : List ℕ) (h : ∀ j, d j ≠ a.getD j 0) :
      fits (front g k) a (front f n) := by
    simp only [fits, front_length]
    intro j hj
    rw [digit_front f hj]
    split
    · next hk => simp only [digit_front g hk, f, hk, ↓reduceIte]
    · next hk => simpa [f, hk] using h j
  exact ⟨hh b hb, hh c hc⟩

private def covers (m : ℕ) (ps : Programs) (g : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ f, FiniteDNC 4 f → (∀ j < k, f j = g j) → ∃ p ∈ ps, ComputesBinaryDNC (table m f) p

private theorem cover_hit {m k : ℕ} {ps : Programs} {g : ℕ → ℕ}
    (h : covers m ps g k) (e : ℕ) :
    ∃ n, ∀ f, FiniteDNC 4 f → (∀ j < k, f j = g j) →
      hit m ps 0 e (front f n) ∨ hit m ps 1 e (front f n) := by
  let P (v : List ℕ) :=
    (∀ j < v.length, v.getD j 0 ∉ diag j) →
    (∀ j < v.length, j < k → v.getD j 0 = g j) →
    hit m ps 0 e v ∨ hit m ps 1 e v
  have hc : ∀ f : ℕ → ℕ, (∀ j, f j < 4) → ∃ N, ∀ v : List ℕ, N ≤ v.length →
      (∀ j < N, f j = v.getD j 0) → P v := by
    intro f hf
    by_cases hd : ∀ j, f j ∉ diag j
    · by_cases ha : ∀ j < k, f j = g j
      · obtain ⟨p, hp, u, hu, hr⟩ := h f ⟨hf, hd⟩ ha
        obtain ⟨N, hN⟩ := test_complete (hr e)
        refine ⟨N, fun v hv he _ _ => ?_⟩
        have hh : hit m ps (u e) e v := ⟨p, hp, hN v hv he⟩
        have := hu.1 e
        rcases show u e = 0 ∨ u e = 1 by omega with hz | ho
        · exact Or.inl (hz ▸ hh)
        · exact Or.inr (ho ▸ hh)
      · push Not at ha
        obtain ⟨j, hj, hne⟩ := ha
        exact ⟨j+1, fun v hv he _ hg =>
          (hne ((he j (by omega)).trans (hg j (by omega) hj))).elim⟩
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      exact ⟨j+1, fun v hv he hd _ => (hd j (by omega) (he j (by omega) ▸ hj)).elim⟩
  obtain ⟨n, hn⟩ := block_cover hc
  refine ⟨n, fun f hf ha => ?_⟩
  have hh := mem_words.mp (front_mem hf.1 n)
  refine hn _ hh.1.ge (hh.1.symm ▸ hh.2) ?_ ?_
  · intro j hj
    rw [digit_front f (by simpa using hj)]
    exact hf.2 j
  · intro j hj hk
    rw [digit_front f (by simpa using hj)]
    exact ha j hk

private theorem robust_hit {m k : ℕ} {ps : Programs} {g : ℕ → ℕ}
    (hg : FiniteDNC 4 g) (h : covers m ps g k) (e : ℕ) :
    ∃ n, robust m ps (front g k) 0 e n ∨ robust m ps (front g k) 1 e n := by
  obtain ⟨n, hn⟩ := cover_hit h e
  refine ⟨n, ?_⟩
  by_contra! hf
  obtain ⟨h₀, h₁⟩ := hf
  unfold robust at h₀ h₁
  push Not at h₀ h₁
  obtain ⟨b, _, hb⟩ := h₀
  obtain ⟨c, _, hc⟩ := h₁
  obtain ⟨f, hd, ha, hfit⟩ := compatible hg k b c
  have hf := front_mem hd.1 n
  exact (hn f hd ha).elim (hb _ hf (hfit n).1) (hc _ hf (hfit n).2)

private theorem extend_word {g : ℕ → ℕ} {k n : ℕ} {v : List ℕ}
    (hg : FiniteDNC 4 g) (hv : v ∈ words n) (hfit : fits (front g k) (front ban n) v) :
    ∃ f, FiniteDNC 4 f ∧ (∀ j < k, f j = g j) ∧ ∀ j < n, f j = v.getD j 0 := by
  obtain ⟨hl, hd⟩ := mem_words.mp hv
  simp only [fits, hl, front_length] at hfit
  let f := fun j => if j < n then v.getD j 0 else g j
  have ha (j) (hj : j < k) : f j = g j := by
    unfold f
    split
    · next hn => simpa only [hj, ↓reduceIte, digit_front g hj] using hfit j hn
    · rfl
  refine ⟨f, ⟨?_, ?_⟩, ha, fun j hj => by simp [f, hj]⟩
  · intro j
    unfold f
    split
    · exact hd j (by assumption)
    · exact hg.1 j
  · intro j
    by_cases hj : j < k
    · rw [ha j hj]
      exact hg.2 j
    unfold f
    split
    · next hn =>
      apply avoid_ban (hd j hn)
      simpa only [hj, ↓reduceIte, digit_front ban hn] using hfit j hn
    · exact hg.2 j

private theorem not_cover {m : ℕ} (l : ℕ) {ps : Programs} (hl : ps.length ≤ l)
    {g : ℕ → ℕ} (hg : FiniteDNC 4 g) (k : ℕ) : ¬covers m ps g k := by
  classical
  induction l generalizing ps g k with
  | zero =>
    intro h
    obtain ⟨p, hp, _⟩ := h g hg (fun _ _ => rfl)
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)] at hp
  | succ l ih =>
    intro h
    obtain ⟨e, i, n, hi, hr⟩ := diagonal_hit m ps (front g k) (robust_hit hg h)
    obtain ⟨v, hv, hf, p, hp, ht⟩ := hr _ (front_mem ban_lt n)
    obtain ⟨g', hg', ha, hb⟩ := extend_word hg hv hf
    have hlen : (ps.erase p).length ≤ l := by rw [List.length_erase_of_mem hp]; omega
    apply ih hlen hg' (max k n)
    intro f hfd hfa
    obtain ⟨q, hq, hq'⟩ := h f hfd fun j hj => (hfa j (by omega)).trans (ha j hj)
    have hne : q ≠ p := by
      rintro rfl
      have ho : i ∈ Packet.Program.run (table m f) q e := by
        apply test_sound ht
        intro j hj
        rw [(mem_words.mp hv).1] at hj
        exact (hfa j (by omega)).trans (hb j hj)
      obtain ⟨u, hu, hur⟩ := hq'
      exact hu.2 e (Part.mem_unique ho (hur e) ▸ hi)
    exact ⟨q, (List.mem_erase_of_ne hne).mpr hq, hq'⟩

end DNCFamily

open DNCFamily in
/-- For blocks of length at least two, every finite list of oracle programs
fails on some single table of paths: none computes a binary DNC function. -/
theorem no_finite_dnc_candidates {m : ℕ} (hm : 2 ≤ m) (ps : List (Packet.Program ∅)) :
    ∃ y : RealCode, (∀ e, Path (unpack (codes m e)) (row y e)) ∧
      ∀ p ∈ ps, ¬ComputesBinaryDNC y p := by
  choose g hg _ _ ha using fun j => spare 0 1 (ban j)
  have hd : FiniteDNC 4 g := ⟨hg, fun j => avoid_ban (hg j) (ha j)⟩
  by_contra! h
  apply not_cover (m := m) ps.length (le_refl _) hd 0
  intro f hf _
  apply h (table m f)
  intro e
  have hrow : row (table m f) e = digits m (f e) := by
    funext j
    simp [row, table]
  have hsize : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [path_iff, hrow, block_digits ((hf.1 e).trans_le hsize)]
  exact hf.2 e

end Positive_Trees
