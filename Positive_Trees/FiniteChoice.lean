module

public import Positive_Trees.EffectivePath
public import Positive_Trees.PrefixFamily

@[expose] public section

namespace Positive_Trees.ChoiceTree

open Encodable List

private theorem computable_any {α β : Type} [Primcodable α] [Primcodable β]
    (d : β) {L : α → List β} {p : α → β → Bool} (hL : Computable L)
    (hp : Computable₂ p) : Computable fun a => (L a).any (p a) := by
  let step (a : α) (q : ℕ × Bool) := q.2 || p a ((L a).getD q.1 d)
  have hs : Computable₂ step :=
    (Primrec.or.to_comp.comp (Computable.snd.comp .snd)
      (hp.comp .fst ((Primrec.list_getD d).to_comp.comp (hL.comp .fst)
        (Computable.fst.comp .snd)))).to₂
  apply (Computable.nat_rec (Computable.list_length.comp hL) (.const false) hs).of_eq
  intro a
  have aux (n : ℕ) (hn : n ≤ (L a).length) :
      Nat.rec (motive := fun _ => Bool) false (fun i b => step a (i, b)) n =
        ((L a).take n).any (p a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [take_succ_eq_append_getElem hn, any_append]
      change step a (n, _) = _
      rw [ih (Nat.le_of_succ_le hn)]
      simp [step, List.getD_eq_getElem?_getD, getElem?_eq_getElem hn]
  simpa only [take_length] using aux _ le_rfl

/-- A node is live precisely when it has extensions at every finite distance. -/
theorem level_test {z : RealCode} (hz : computes ∅ z) (hc : Closed (unpack z)) :
    ∃ P : Word → ℕ → Bool, Computable₂ P ∧ (∀ w, Live (unpack z) w ↔ ∀ n, P w n = true) := by
  let P (w : Word) (n : ℕ) := (Density.words n).any fun v => z (encode (w ++ v))
  refine ⟨P, ?_, fun w => ?_⟩
  · have hp : Computable₂ (fun a : Word × ℕ => fun v : Word => z (encode (a.1 ++ v))) :=
      (((computes_empty_iff z).mp hz).comp (Computable.encode.comp
        (Computable.list_append.comp (Computable.fst.comp .fst) .snd))).to₂
    exact computable_any [] (Packet.Program.words_prim.to_comp.comp .snd) hp
  simp only [P, any_eq_true, Density.mem_words]
  constructor
  · intro h n
    obtain ⟨_, ht, ⟨v, rfl⟩, hv⟩ := h (w.length + n)
    rw [length_append, Nat.add_le_add_iff_left] at hv
    exact ⟨v.take n, by simp [hv], hc ((prefix_append_right_inj w).mpr (take_prefix n v)) ht⟩
  · intro h n
    obtain ⟨v, hv, ht⟩ := h n
    exact ⟨w ++ v, ht, prefix_append _ _, by simp [hv]⟩

end Positive_Trees.ChoiceTree
