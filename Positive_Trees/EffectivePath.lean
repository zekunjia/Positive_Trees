module

public import Positive_Trees.Rank

@[expose] public section

namespace Positive_Trees

open Encodable List

theorem computes_empty_iff (x : RealCode) : computes ∅ x ↔ Computable x := by
  rw [← Computable.encode_iff]
  have he : (fun n => Part.some (encode (x n))) = tape x := by
    funext n
    simp only [tape]
    cases x n <;> rfl
  change computes ∅ x ↔ Partrec (fun n => Part.some (encode (x n)))
  rw [he]
  exact ⟨fun h => Partrec.nat_iff.mpr
    (Nat.RecursiveIn.partrec_of_oracle (fun _ hc => False.elim hc) h),
    fun h => Nat.Partrec.recursiveIn (Partrec.nat_iff.mp h)⟩

def greedyStep (r : RealCode) (s : Word) : Word :=
  cond (r (encode (s ++ [false]))) (s ++ [false]) (s ++ [true])

theorem greedyStep_computable {r : RealCode} (hr : computes ∅ r) :
    Computable (greedyStep r) := by
  have app (b : Bool) : Computable (fun w : Word => w ++ [b]) :=
    (Primrec.list_append.comp .id (.const [b])).to_comp
  exact Computable.cond (((computes_empty_iff r).mp hr).comp
    (Computable.encode.comp (app false))) (app false) (app true)

theorem chain_computable {f : Word → Word} (hf : Computable f) (s : Word) :
    Computable (chain f s) := by
  have step : Computable₂ (fun (_ : ℕ) (p : ℕ × Word) => f p.2) :=
    (hf.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const s) step).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem limitBits_computable {u : ℕ → Word} (hu : Computable u) :
    computes ∅ (limitBits u) := by
  apply (computes_empty_iff _).mpr
  exact (Primrec.list_getD false).to_comp.comp (hu.comp Computable.succ) .id

theorem effective_path_of_pruned {r : RealCode} (hr : computes ∅ r)
    (hc : Closed (unpack r)) (hroot : unpack r [])
    (hp : ∀ s, unpack r s → ∃ b, unpack r (s ++ [b])) :
    ∃ x, computes ∅ x ∧ Path (unpack r) x := by
  have step (s : Word) (hs : unpack r s) :
      unpack r (greedyStep r s) ∧ s <+: greedyStep r s ∧ s.length < (greedyStep r s).length := by
    unfold greedyStep
    cases h : r (encode (s ++ [false])) with
    | true => exact ⟨h, prefix_append _ _, by simp⟩
    | false =>
      obtain ⟨b, hb⟩ := hp s hs
      cases b with
      | true => exact ⟨hb, prefix_append _ _, by simp⟩
      | false => simp [unpack, h] at hb
  exact ⟨_, limitBits_computable (chain_computable (greedyStep_computable hr) []),
    (chain_limit hc hroot step).1⟩

theorem effective_path {r : RealCode} (hr : computes ∅ r) (hroot : unpack r [])
    (he : ∀ s, unpack r s → ∃ x ∈ cylinder s, Path (unpack r) x) :
    ∃ x, computes ∅ x ∧ Path (unpack r) x := by
  have hc : Closed (unpack r) := by
    intro s t hp ht
    obtain ⟨x, hx, path⟩ := he t ht
    have h : seg x s.length = s := cyl_anti hp hx
    exact h ▸ path s.length
  refine effective_path_of_pruned hr hc hroot fun s hs => ?_
  obtain ⟨x, hx, path⟩ := he s hs
  have h : seg x s.length = s := hx
  have p := seg_mono x (Nat.le_succ s.length)
  rw [h] at p
  obtain ⟨l, hl⟩ := p
  have eq := congrArg List.length hl
  simp only [List.length_append, seg_length] at eq
  match l with
  | [] => simp at eq
  | [b] => exact ⟨b, by rw [hl]; exact path _⟩
  | _ :: _ :: l => simp at eq

theorem effective_path_of_perfect {r : RealCode} (hr : computes ∅ r)
    (hp : Perfect (unpack r)) : ∃ x, computes ∅ x ∧ Path (unpack r) x := by
  refine effective_path_of_pruned hr hp.2.1 hp.1 fun s hs => ?_
  obtain ⟨_, ⟨l, rfl⟩, hl, _⟩ := hp.2.2 _ hs
  cases l with
  | nil => exact ⟨false, by simpa using hl⟩
  | cons b l =>
    exact ⟨b, hp.2.1 (t := s ++ b::l ++ [false]) ⟨l ++ [false], by simp⟩ hl⟩

end Positive_Trees
