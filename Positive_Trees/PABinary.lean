module

public import Positive_Trees.DNC
public import Positive_Trees.BranchChoice
public import Positive_Trees.FiniteChoice

@[expose] public section

namespace Positive_Trees

open Denumerable Encodable Nat.Partrec.Code
open Nat.Partrec (Code)

namespace BinaryDNC

/-- At level n forbid only diagonal values seen within n steps. -/
private def test (w : Word) : Bool :=
  decide (∀ e < w.length, evaln w.length (ofNat Code e) e ≠ some (w.getD e false).toNat)

private theorem test_primrec : Primrec test := by
  have hit : PrimrecRel (fun e (w : Word) =>
      evaln w.length (ofNat Code e) e = some (w.getD e false).toNat) :=
    Primrec.eq.comp
      (primrec_evaln.comp (((Primrec.list_length.comp .snd).pair
        ((Primrec.ofNat Code).comp .fst)).pair .fst))
      (Primrec.option_some.comp ((Primrec.dom_bool Bool.toNat).comp
        ((Primrec.list_getD false).comp .snd .fst)))
  have good : PrimrecPred (fun w : Word => ∀ e < w.length,
      evaln w.length (ofNat Code e) e ≠ some (w.getD e false).toNat) :=
    (hit.not.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length)
      Primrec.id).of_eq (by simp)
  exact good.decide

private def tree : RealCode := fun i => test (Search.word i)

private theorem mem_tree (w : Word) : unpack tree w ↔
    ∀ e < w.length, evaln w.length (ofNat Code e) e ≠ some (w.getD e false).toNat := by
  simp [unpack, tree, test]

private theorem closed : Closed (unpack tree) := by
  rintro w _ ⟨v,rfl⟩ h
  rw [mem_tree] at h ⊢
  intro e he hhit
  apply h e (by simp; omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left he, ← List.getD_eq_getElem?_getD]
  exact evaln_mono (by simp) hhit

private theorem infinite : InfiniteTree (unpack tree) := by
  intro n
  let x : RealCode := fun e => decide (evaln n (ofNat Code e) e = some 0)
  refine ⟨seg x n, ?_, seg_length _ _⟩
  rw [mem_tree, seg_length]
  intro e he
  by_cases h : evaln n (ofNat Code e) e = some 0 <;>
    simp [seg, List.getD_eq_getElem?_getD, he, x, h]

private theorem of_pa {O : Tapes} (h : PADegree O) : ∃ f, Total O f ∧ FiniteDNC 2 f := by
  have ht : computes ∅ tree :=
    (computes_empty_iff _).mpr (test_primrec.comp Search.pr_word).to_comp
  obtain ⟨x, hx, hp⟩ := h tree ht closed infinite
  refine ⟨fun e => (x e).toNat, hx, ?_, fun e he => ?_⟩
  · intro e
    change (x e).toNat < 2
    cases x e <;> decide
  obtain ⟨n, hn⟩ := evaln_complete.mp he
  have lt : e < n := evaln_bound hn
  have hl := (mem_tree _).mp (hp n)
  rw [seg_length] at hl
  exact hl e lt (by simpa [seg, List.getD_eq_getElem?_getD, lt] using hn)

/-- Search for evidence that one child has no extension at a given distance.
Only a live parent matters, in which case at most one child can fail. -/
private def failure (P : Word → ℕ → Bool) (i n : ℕ) : Option ℕ :=
  cond (P (Search.word i ++ [false]) n)
    (cond (P (Search.word i ++ [true]) n) none (some 1)) (some 0)

private theorem failure_computable {P : Word → ℕ → Bool} (hp : Computable₂ P) :
    Computable₂ (failure P) := by
  have child (b : Bool) : Computable
      (fun q : ℕ × ℕ => P (Search.word q.1 ++ [b]) q.2) :=
    hp.comp (Computable.list_append.comp (Search.pr_word.to_comp.comp .fst) (.const [b])) .snd
  exact (Computable.cond (child false)
    (Computable.cond (child true) (.const none) (.const (some 1))) (.const (some 0))).to₂

private theorem live_of_avoid {T : Tree} {P : Word → ℕ → Bool}
    (hp : ∀ w, Live T w ↔ ∀ n, P w n = true) {w : Word} (hw : Live T w) (b : Bool)
    (h : b.toNat ∉ Nat.rfindOpt (failure P (encode w))) : Live T (w ++ [b]) := by
  by_contra bad
  have other : ∀ n, P (w ++ [!b]) n = true := by
    apply (hp _).mp
    cases b
    · exact hw.branch.resolve_left bad
    · exact hw.branch.resolve_right bad
  have step (k : ℕ) : failure P (encode w) k =
      cond (P (w ++ [b]) k) none (some b.toNat) := by
    specialize other k
    cases b <;> simp [failure] at other ⊢ <;> simp [other]
  rw [hp] at bad
  push Not at bad
  obtain ⟨n, hn⟩ := bad
  have dom : (Nat.rfindOpt (failure P (encode w))).Dom :=
    Nat.rfindOpt_dom.mpr ⟨n, b.toNat, by simp [step, hn]⟩
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec ha
  rw [step] at hm
  have eq : a = b.toNat := by
    cases he : P (w ++ [b]) m <;> simp [he] at hm
    exact hm.symm
  exact h (eq ▸ ha)

private theorem to_pa {O : Tapes} {f : ℕ → ℕ} (ht : Total O f) (hf : FiniteDNC 2 f) :
    PADegree O := by
  intro z hz hc hi
  obtain ⟨P, hp, spec⟩ := ChoiceTree.level_test hz hc
  have hbad : Nat.Partrec (fun i => Nat.rfindOpt (failure P i)) :=
    Partrec.nat_iff.mp (Partrec.rfindOpt (failure_computable hp))
  obtain ⟨g, hg, bound, avoid⟩ := hf.avoid ht hbad
  let bits : RealCode := fun i => decide (g i = 1)
  have val (i : ℕ) : (bits i).toNat = g i := by
    have h := bound i
    rcases (show g i = 0 ∨ g i = 1 by omega) with h | h <;> simp [bits, h]
  have hb : computes O bits := by
    change Total O (fun i => (bits i).toNat)
    exact (funext val).symm ▸ hg
  apply ChoiceTree.path_of_choices hc hi hb
  intro w hw
  apply live_of_avoid spec hw
  rw [val]
  exact avoid _

end BinaryDNC

/-- PA degree is equivalent to computing a binary diagonally noncomputable function. -/
theorem pa_iff_binary_dnc (O : Tapes) : PADegree O ↔ ∃ f, Total O f ∧ FiniteDNC 2 f :=
  ⟨BinaryDNC.of_pa, fun ⟨_, ht, hf⟩ => BinaryDNC.to_pa ht hf⟩

end Positive_Trees
