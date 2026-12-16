module

public import Positive_Trees.SeparatorOutputs

public section

namespace Positive_Trees.BoundedUse

private def weight (w : Word) : ℕ := (w.filter id).length

private theorem weight_prim : Primrec weight := by
  have hp : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp .id (.const true)
  apply (Primrec.list_length.comp (Primrec.listFilter hp)).of_eq
  intro w
  simp
  rfl

private theorem weight_succ (X : RealCode) (i : ℕ) :
    weight (seg X (i+1)) = weight (seg X i) + (X i).toNat := by
  have he : seg X (i+1) = seg X i ++ [X i] := by
    unfold seg
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  cases e : X i <;> simp [weight, he, e]

private theorem block_weight {L X : RealCode} {s t p : ℕ} {d : Bool}
    (hp : s ≤ p) (hl : L p ≠ true) (ht : s ≤ t)
    (hx : ∀ i, s ≤ i → i < t → X i = if i = p then d else L i) :
    weight (seg X t) - weight (seg X s) =
      weight (seg L t) - weight (seg L s) + (if p < t then d.toNat else 0) := by
  induction t, ht using Nat.le_induction with
  | base => simp [Nat.not_lt.mpr hp]
  | succ t ht ih =>
    have mono (A : RealCode) : weight (seg A s) ≤ weight (seg A t) := by
      obtain ⟨w, he⟩ := seg_mono A ht
      rw [← he]
      simp [weight]
    have hX := mono X
    have hL := mono L
    specialize ih (fun i hi hj => hx i hi (Nat.lt_succ_of_lt hj))
    rw [weight_succ, weight_succ, hx t ht (Nat.lt_succ_self t)]
    by_cases he : t = p
    · subst t
      simp [hl] at ih ⊢
      omega
    · rw [ite_eq_right he]
      split_ifs at ih ⊢ <;> omega

private theorem set_parity (n : ℕ) (y : Bool) :
    ∃ d : Bool, decide ((n + d.toNat) % 2 = 1) = y := by
  by_cases h : decide (n % 2 = 1) = y
  · exact ⟨false, by simpa using h⟩
  · refine ⟨true, ?_⟩
    cases y <;> simp at h ⊢ <;> omega

/-- A free position in each computably delimited block suffices to prescribe all parities. -/
theorem HasBoundedSubset.parity {L N : RealCode} (h : HasBoundedSubset L N)
    (hl : ∀ i, L i = true → N i = true) : UniformTruthTable L N := by
  classical
  obtain ⟨W, hw, b, hb, hW⟩ := h
  let a (j : ℕ) : ℕ := Nat.rec 0 (fun _ z => b z) j
  have ha : Computable a :=
    Computable.nat_rec .id (.const 0) (hb.comp (Computable.snd.comp .snd)).to₂
  have free (j) : ∃ i, a j ≤ i ∧ i < a (j+1) ∧ N i = true ∧ L i ≠ true := by
    obtain ⟨i, hi, hwi, hr⟩ := hW (a j)
    refine ⟨i, ?_, hi, hw i hwi⟩
    exact hr ▸ (List.length_filter_le _ _).trans_eq (seg_length W i)
  choose p hleft hright hn hz using free
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun j => (hleft j).trans_lt (hright j)
  let f (q : ℕ × Word) :=
    decide ((weight q.2 - weight (q.2.take (a q.1))) % 2 = 1)
  have hf : Computable f := by
    have odd : Primrec (fun n : ℕ => decide (n % 2 = 1)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1)).decide
    exact odd.to_comp.comp (Primrec.nat_sub.to_comp.comp (weight_prim.to_comp.comp .snd)
      (weight_prim.to_comp.comp (Primrec.list_take.to_comp.comp (ha.comp .fst) .snd)))
  refine ⟨_, ha.comp Computable.succ, f, hf, ?_⟩
  intro Y
  choose d hd using fun j =>
    set_parity (weight (seg L (a (j+1))) - weight (seg L (a j))) (Y j)
  let X : RealCode := fun i => decide (L i = true ∨ ∃ j, p j = i ∧ d j = true)
  refine ⟨X, fun i hi => decide_eq_true (Or.inl hi), ?_, ?_⟩
  · intro i hi
    rcases of_decide_eq_true hi with hli | ⟨j, rfl, _⟩
    · exact hl i hli
    · exact hn j
  intro j
  have ht := (hm (Nat.lt_succ_self j)).le
  have hx (i) (hi : a j ≤ i) (hi' : i < a (j+1)) :
      X i = if i = p j then d j else L i := by
    have uniq (k) (hk : p k = i) : k = j := by
      rcases lt_trichotomy k j with h | h | h
      · exact False.elim (((hright k).trans_le (hm.monotone h)).not_ge (hk ▸ hi))
      · exact h
      · exact False.elim (hi'.not_ge ((hm.monotone h).trans (hk ▸ hleft k)))
    have selected : (∃ k, p k = i ∧ d k = true) ↔ p j = i ∧ d j = true := by
      refine ⟨?_, fun h => ⟨j, h⟩⟩
      rintro ⟨k, hk, hd⟩
      exact uniq k hk ▸ And.intro hk hd
    by_cases he : i = p j
    · subst i
      simp [X, selected, hz]
    · simp [X, selected, he, Ne.symm he]
  simp only [f, Packet.Program.seg_take X ht]
  rw [block_weight (hleft j) (hz j) ht hx, ite_eq_left (hright j)]
  exact hd j

end Positive_Trees.BoundedUse
