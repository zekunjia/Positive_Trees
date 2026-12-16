module

public import Positive_Trees.PrefixFamily

@[expose] public section

namespace Positive_Trees.BoundedUse

/-- One partial computable decoder and computable use bound work for all oracles in S. -/
def uniformWtt (Y : RealCode) (S : Set RealCode) : Prop :=
  ∃ u : ℕ → ℕ, Computable u ∧ ∃ f : ℕ × Word → Part Bool, Partrec f ∧
    ∀ X ∈ S, ∀ j, Y j ∈ f (j, seg X (u j))

/-- Weak truth-table reducibility of Y to X. -/
def wtt (Y X : RealCode) : Prop := uniformWtt Y {X}

/-- Weak truth-table equivalence. -/
def SameWttDegree (X Y : RealCode) : Prop := wtt X Y ∧ wtt Y X

variable {X Y Z : RealCode} {S : Set RealCode}

theorem uniformWtt.at_oracle (h : uniformWtt Y S) (hx : X ∈ S) : wtt Y X := by
  obtain ⟨u, hu, f, hf, hs⟩ := h
  exact ⟨u, hu, f, hf, fun _ h => Set.mem_singleton_iff.mp h ▸ hs X hx⟩

theorem wtt.of_reindex {p : ℕ → ℕ} (hp : Computable p)
    (h : ∀ j, Y j = X (p j)) : wtt Y X := by
  refine ⟨fun j => p j + 1, Computable.succ.comp hp, _,
    ((Primrec.list_getD false).to_comp.comp .snd (hp.comp .fst)).partrec, ?_⟩
  rintro _ rfl j
  simp [h, seg, List.getD_eq_getElem?_getD, -List.ofFn_succ]

theorem wtt.refl (X : RealCode) : wtt X X :=
  of_reindex Computable.id (fun _ => rfl)

def totalUse (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i s => u i + s) n

theorem totalUse_computable {u : ℕ → ℕ} (hu : Computable u) :
    Computable (totalUse u) :=
  Computable.nat_rec .id (.const 0) (Primrec.nat_add.to_comp.comp
    (hu.comp (Computable.fst.comp .snd)) (Computable.snd.comp .snd)).to₂

theorem use_le (u : ℕ → ℕ) {i n : ℕ} (h : i < n) : u i ≤ totalUse u n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change u i ≤ u n + totalUse u n
    rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with rfl | lt
    · omega
    · exact (ih lt).trans (Nat.le_add_left _ _)

theorem prefix_decoder (h : wtt Y X) :
    ∃ u : ℕ → ℕ, Computable u ∧ ∃ f : ℕ × Word → Part Word, Partrec f ∧
      ∀ n, seg Y n ∈ f (n, seg X (u n)) := by
  obtain ⟨u, hu, f, hf, hs⟩ := h
  let step (p : ℕ × Word) (q : ℕ × Word) :=
    (f (q.1, p.2.take (u q.1))).map (fun b => q.2 ++ [b])
  have hstep : Partrec₂ step := by
    have hi : Computable (fun x : (ℕ × Word) × ℕ × Word => x.2.1) :=
      Computable.fst.comp .snd
    exact ((hf.comp (hi.pair (Primrec.list_take.to_comp.comp (hu.comp hi)
      (Computable.snd.comp .fst)))).map (Primrec.list_concat.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp .fst)) .snd).to₂).to₂
  refine ⟨_, totalUse_computable hu, _,
    Partrec.nat_rec .fst (Partrec.const' (Part.some ([] : Word))) hstep, ?_⟩
  intro n
  suffices ∀ k ≤ n, seg Y k ∈ Nat.rec (motive := fun _ => Part Word)
      (Part.some ([] : Word))
      (fun i w => w.bind (fun v => step (n, seg X (totalUse u n)) (i,v))) k by
    exact this n le_rfl
  intro k hk
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    have he : seg Y (k+1) = seg Y k ++ [Y k] := by
      unfold seg
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [he]
    apply Part.mem_bind (ih (by omega))
    change seg Y k ++ [Y k] ∈ (f (k, (seg X (totalUse u n)).take (u k))).map _
    rw [Packet.Program.seg_take X (use_le u hk)]
    exact Part.mem_map _ (hs X (Set.mem_singleton _) k)

theorem wtt.trans (h : wtt Z Y) (g : wtt Y X) : wtt Z X := by
  obtain ⟨u, hu, f, hf, hs⟩ := h
  obtain ⟨v, hv, p, hp, ht⟩ := prefix_decoder g
  refine ⟨_, hv.comp hu, _, (hp.comp ((hu.comp .fst).pair .snd)).bind
    (hf.comp ((Computable.fst.comp .fst).pair .snd)).to₂, ?_⟩
  rintro _ rfl j
  exact Part.mem_bind (ht (u j)) (hs Y (Set.mem_singleton _) j)

theorem SameWttDegree.trans (h : SameWttDegree X Y) (g : SameWttDegree Y Z) :
    SameWttDegree X Z := ⟨h.1.trans g.1, g.2.trans h.2⟩

/-- Every weak truth-table reduction gives a Turing reduction. -/
theorem wtt.to_computes (h : wtt Y X) : computes {tape X} Y := by
  obtain ⟨u, hu, f, hf, hs⟩ := h
  have step : Partrec (fun k : ℕ =>
      (f (k.unpair.1, Search.word k.unpair.2)).map Bool.toNat) :=
    (hf.comp (((Primrec.fst.comp Primrec.unpair).pair
      (Search.pr_word.comp (Primrec.snd.comp Primrec.unpair))).to_comp)).map
        ((Primrec.dom_bool Bool.toNat).comp .snd).to_comp.to₂
  have read := Packet.ArrayCheck.read_segment (x := X) (O := {tape X})
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
  have useU : Total {tape X} u := (Partrec.nat_iff.mp hu.partrec).recursiveIn
  have input := (Total.prim Primrec.id).pair (read.comp useU)
  apply (Nat.RecursiveIn.comp (Partrec.nat_iff.mp step).recursiveIn input).of_eq_tot
  intro j
  apply Part.mem_bind (Part.mem_some _)
  simp only [Nat.unpair_pair, Search.word_encode, id_eq]
  exact Part.mem_map _ (hs X (Set.mem_singleton _) j)

theorem SameWttDegree.of_join {X Z : RealCode} (he : wtt (fun j => X (2*j)) Z)
    (ho : ∀ j, X (2*j+1) = Z j) : SameWttDegree X Z := by
  constructor
  · obtain ⟨u, hu, f, hf, hs⟩ := he
    let m (j : ℕ) := j / 2
    have hm : Primrec m := Primrec.nat_div.comp .id (.const 2)
    let v (j) := u (m j) + (m j + 1)
    have hv : Computable v :=
      Primrec.nat_add.to_comp.comp (hu.comp hm.to_comp) (Primrec.succ.comp hm).to_comp
    let pick (z : ℕ × Word) (b : Bool) := if z.1 % 2 = 0 then b else z.2.getD (m z.1) false
    have hp : Primrec₂ pick := by
      have i : Primrec (fun z : (ℕ × Word) × Bool => z.1.1) := Primrec.fst.comp .fst
      exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp i (.const 2)) (.const 0))
        .snd ((Primrec.list_getD false).comp (Primrec.snd.comp .fst) (hm.comp i))).to₂
    have hi : Computable (fun z : ℕ × Word => m z.1) := hm.to_comp.comp .fst
    refine ⟨v, hv, _, (hf.comp (hi.pair (Primrec.list_take.to_comp.comp
      (hu.comp hi) .snd))).map hp.to_comp, ?_⟩
    intro W hw j
    obtain rfl := (Set.mem_singleton_iff.mp hw).symm
    have eq : pick (j, seg Z (v j)) (X (2*m j)) = X j := by
      have lt : m j < v j := by unfold v; omega
      have bit : (seg Z (v j)).getD (m j) false = Z (m j) := by
        simp [seg, List.getD_eq_getElem?_getD, lt, -List.ofFn_succ]
      simp only [pick, bit, ← ho]
      split <;> congr 1 <;> unfold m <;> omega
    simp only [Packet.Program.seg_take Z (show u (m j) ≤ v j from Nat.le_add_right _ _)]
    exact eq ▸ Part.mem_map (pick (j, seg Z (v j))) (hs Z (Set.mem_singleton _) (m j))
  · have h : Primrec (fun j : ℕ => 2*j+1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)
    exact wtt.of_reindex h.to_comp fun j => (ho j).symm

end Positive_Trees.BoundedUse
