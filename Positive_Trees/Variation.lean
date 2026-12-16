module

public import Positive_Trees.DecoderCylinder

@[expose] public section

namespace Positive_Trees.BoundedUse

open Translations

/-- The coordinates on which the decoder output varies over a given cylinder. -/
noncomputable def varies (s : Word) (p : Decoder) : RealCode := by
  classical
  exact fun i => decide (∃ y : RealCode, output p (prepend s y) i ≠
    output p (prepend s (fun _ => false)) i)

theorem varies_spec (s : Word) (p : Decoder) (i : ℕ) :
    varies s p i = true ↔ ∃ y : RealCode, output p (prepend s y) i ≠
      output p (prepend s (fun _ => false)) i := by
  simp [varies]

private def padded (w : Word) : RealCode := fun i => w.getD i false

private def query (s : Word) (z : Word × Word) : Word :=
  (List.range z.1.length).map (fun j =>
    if j % 2 = 0 then z.1.getD (j/2) false else (s ++ z.2).getD (j/2) false)

private theorem query_prim (s : Word) : Primrec (query s) := by
  have i : Primrec (fun p : (Word × Word) × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp .snd (.const 2)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp .fst))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
      ((Primrec.list_getD false).comp (Primrec.fst.comp .fst) i)
      ((Primrec.list_getD false).comp
        (Primrec.list_append.comp (.const s) (Primrec.snd.comp .fst)) i)).to₂

private theorem query_spec (s w : Word) (n : ℕ) :
    query s (seg halting n, w) = seg (merge halting (prepend s (padded w))) n := by
  have eq (i : ℕ) : (s ++ w).getD i false = prepend s (padded w) i := by
    by_cases hi : i < s.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, prepend, hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (not_lt.mp hi),
        prepend, hi, padded]
  apply List.ext_getElem (by simp [query])
  intro i _ hi
  rw [seg_length] at hi
  have he : (seg halting n).getD (i/2) false = halting (i/2) := by
    have hlt : i/2 < n := by omega
    simp [List.getD_eq_getElem?_getD, seg, hlt]
  simp only [query, List.getElem_map, List.getElem_range, he, eq]
  simp [seg, merge]

private theorem varies_finite (s : Word) (p : Decoder) (i : ℕ) :
    varies s p i = true ↔
      ∃ w ∈ Density.words (p.1.val i), output p (prepend s (padded w)) i ≠
        output p (prepend s (padded [])) i := by
  have eq : padded [] = fun _ => false := by funext j; simp [padded]
  rw [varies_spec, eq]
  refine ⟨?_, fun ⟨w, _, hw⟩ => ⟨_, hw⟩⟩
  rintro ⟨y, hy⟩
  let n := p.1.val i
  have hs : seg (prepend s (padded (seg y n))) n = seg (prepend s y) n := by
    apply seg_ext
    intro j hj
    have hlt : j - s.length < n := by omega
    simp [prepend, padded, seg, List.getD_eq_getElem?_getD, hlt]
  refine ⟨seg y n, (Density.mem_words _ _).mpr (seg_length _ _), ?_⟩
  have he : output p (prepend s (padded (seg y n))) i = output p (prepend s y) i := by
    have he' := merge_seg hs
    unfold n at he' ⊢
    unfold output
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, he']
  rwa [he]

private theorem partial_exists {f : (ℕ × Word) → ℕ → Part Bool} (hf : Partrec₂ f)
    {v : ℕ × Word → ℕ} (hv : Computable v) :
    ∃ g, Partrec g ∧ ∀ (x : ℕ × Word) (b : ℕ → Bool), (∀ j, b j ∈ f x j) →
      ∀ a : Bool, (a = true ↔ ∃ j < v x, b j = true) → a ∈ g x := by
  classical
  let step (x : ℕ × Word) (q : ℕ × Bool) := (f x q.1).map (fun e => q.2 || e)
  have hs : Partrec₂ step :=
    ((hf.comp .fst (Computable.fst.comp .snd)).map
      (Primrec.or.to_comp.comp (Computable.snd.comp (Computable.snd.comp .fst)) .snd).to₂).to₂
  refine ⟨_, Partrec.nat_rec hv (Partrec.const' (Part.some false)) hs, ?_⟩
  intro x b hb a ha
  let t (n : ℕ) := decide (∃ j < n, b j = true)
  have he : a = t (v x) := by
    apply Bool.eq_iff_iff.mpr
    simp [t, ha]
  rw [he]
  suffices ∀ n, t n ∈ Nat.rec (motive := fun _ => Part Bool) (Part.some false)
      (fun i w => w.bind (fun r => step x (i,r))) n from this (v x)
  intro n
  induction n with
  | zero => simp [t]
  | succ n ih =>
    have eq : t (n+1) = (t n || b n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [t, decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨j, hj, ej⟩
        obtain h | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
        · exact Or.inl ⟨j, h, ej⟩
        · exact Or.inr ej
      · rintro (⟨j, hj, ej⟩ | e)
        · exact ⟨j, by omega, ej⟩
        · exact ⟨n, by omega, e⟩
    rw [eq]
    exact Part.mem_bind ih (Part.mem_map (fun e => t n || e) (hb n))

/-- If the decoder is defined on the cylinder, the halting set decides which
output bits vary there with computably bounded use. -/
theorem variation_wtt (s : Word) (p : Decoder) (h : ∀ (y : RealCode) (i : ℕ),
    output p (prepend s y) i ∈ p.2.val (i, seg (merge halting (prepend s y)) (p.1.val i))) :
    wtt (varies s p) halting := by
  let ws (x : ℕ × Word) := Density.words x.2.length
  let read (x : ℕ × Word) (w : Word) := p.2.val (x.1, query s (x.2, w))
  let f (x : ℕ × Word) (j : ℕ) := (read x []).bind fun a =>
    (read x ((ws x).getD j [])).map fun b => decide (b ≠ a)
  have hw : Computable ws :=
    (Packet.Program.words_prim.comp (Primrec.list_length.comp .snd)).to_comp
  have hr : Partrec₂ read :=
    (p.2.property.comp ((Computable.fst.comp .fst).pair
      ((query_prim s).to_comp.comp ((Computable.snd.comp .fst).pair .snd)))).to₂
  have hf : Partrec₂ f := by
    have hg : Computable (fun z : (ℕ × Word) × ℕ => (ws z.1).getD z.2 []) :=
      (Primrec.list_getD []).to_comp.comp (hw.comp .fst) .snd
    exact ((hr.comp .fst (.const [])).bind
      ((hr.comp (Computable.fst.comp .fst) (hg.comp .fst)).map
        ((Primrec.dom_bool₂ (fun a b => decide (b ≠ a))).comp
          (Primrec.snd.comp .fst) .snd).to_comp.to₂).to₂).to₂
  obtain ⟨g, hg, he⟩ := partial_exists hf (Primrec.list_length.to_comp.comp hw)
  refine ⟨p.1.val, p.1.property, g, hg, ?_⟩
  rintro _ rfl i
  let x := (i, seg halting (p.1.val i))
  let r (w) := output p (prepend s (padded w)) i
  have hit (w : Word) : r w ∈ read x w := by
    simpa only [read, x, query_spec] using h (padded w) i
  let b (j : ℕ) := decide (r ((ws x).getD j []) ≠ r [])
  have hb (j) : b j ∈ f x j :=
    Part.mem_bind (hit []) (Part.mem_map (fun e => decide (e ≠ r [])) (hit _))
  apply he x b hb
  have eq : ws x = Density.words (p.1.val i) := by simp [ws, x]
  rw [varies_finite, ← eq]
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨j, hj, by simpa [b, r, List.getD_eq_getElem?_getD, hj] using hne⟩
  · rintro ⟨j, hj, hne⟩
    exact ⟨(ws x)[j], List.getElem_mem _, by
      simpa [b, r, List.getD_eq_getElem?_getD, hj] using hne⟩

end Positive_Trees.BoundedUse
