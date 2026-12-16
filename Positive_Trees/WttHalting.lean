module

public import Positive_Trees.BoundedUse
public import Positive_Trees.SeparatorStage
public import Positive_Trees.Halting

@[expose] public section

namespace Positive_Trees.BoundedUse

open Separator Sharp Fair Denumerable Nat.Partrec Nat.Partrec.Code

theorem uniform_of_avoidance {S : Set RealCode} {a : Code} {c : ℕ → RealCode}
    (ha : presents a c) (ht : ∀ j, Closed (unpack (c j)))
    (hx : ∀ X ∈ S, ∀ j, X j = true → μ.real {x | Path (unpack (c j)) x} ≠ 1)
    {N : ℕ → ℕ} (hN : Computable N) {f : ℕ → ℕ → ℕ} (hf : Computable₂ f)
    (hn : ∀ X ∈ S, ∀ e t, readyAt a (seg X (N e)) (N e) t →
      f e t ∉ eval (ofNat Code e) e) :
    uniformWtt halting S := by
  classical
  obtain ⟨p, hp, he⟩ := delayed_index haltSeen_prim.to_comp hf
  let test (z : ℕ × Word) (s : ℕ) := decide (readyAt a z.2 z.2.length s)
  have hw : Primrec₂ test := by
    have hw : Primrec (fun z : (ℕ × Word) × ℕ => z.1.2) := Primrec.snd.comp .fst
    exact ((wait_prim a).comp
      (hw.pair ((Primrec.list_length.comp hw).pair .snd))).decide.to₂
  have hdec : Partrec (fun z : ℕ × Word =>
      (Nat.rfind (test z)).map (haltSeen z.1)) :=
    (Partrec.rfind hw.to_comp.partrec₂).map
      (haltSeen_prim.to_comp.comp (Computable.fst.comp .fst) .snd).to₂
  refine ⟨_, hN.comp hp.to_comp, _, hdec, fun X hX j => ?_⟩
  let n := N (p j)
  obtain ⟨b, _, bound⟩ := wait_bound ha ht
    (O := {tape X}) (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) (hx X hX)
  have ok : test (j, seg X n) (b n) = true := by
    simp only [test, seg_length, decide_eq_true_eq]
    intro i hi
    simpa [seg, List.getD_eq_getElem?_getD, hi] using bound n (b n) le_rfl i hi
  obtain ⟨s, hs, _⟩ := Nat.rfind_min' ok
  have hr : readyAt a (seg X n) n s := by
    have htest : test (j, seg X n) s = true := (Nat.rfind_spec hs).2
    simpa [test] using htest
  have eq := halting_by j s (he j (p j)) (fun t ht => hn X hX (p j) t
    (fun i hi h => seen_mono ht (hr i hi h)))
  rw [eq]
  exact Part.mem_map _ hs

end Positive_Trees.BoundedUse
