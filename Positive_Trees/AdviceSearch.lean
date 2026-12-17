module

public import Positive_Trees.AdviceGame
public import Positive_Trees.AdviceSearchMasks

@[expose] public section

namespace Positive_Trees

open CompactGame AdviceSearch Sharp Fair

namespace AdviceSearch

private abbrev Position := ℕ × Box

private noncomputable def update (d j : ℕ) (p : Position) : Position :=
  if d < p.2.length then (p.1, p.2.eraseIdx j)
  else (p.1+1, candidates d (p.1+1))

private noncomputable def replay (d : ℕ) (h : List ℕ) : Position :=
  h.foldr (update d) (0, candidates d 0)

private theorem replay_prim (d : ℕ) : Primrec (replay d) := by
  have erase : Primrec₂ (fun j (B : Box) => B.eraseIdx j) := by
    apply (Primrec.list_append.comp (Primrec.list_take.comp .fst .snd)
      (Primrec.list_drop.comp (Primrec.succ.comp .fst) .snd)).to₂.of_eq
    intro j B
    exact (List.eraseIdx_eq_take_drop_succ B j).symm
  have next : Primrec₂ (update d) := by
    have hn : Primrec (fun p : ℕ × Position => p.2.1) := Primrec.fst.comp .snd
    have hb : Primrec (fun p : ℕ × Position => p.2.2) := Primrec.snd.comp .snd
    exact (Primrec.ite (Primrec.nat_lt.comp (.const d) (Primrec.list_length.comp hb))
      (hn.pair (erase.comp .fst hb)) ((Primrec.succ.comp hn).pair
        ((candidates_prim d).comp (Primrec.succ.comp hn)))).to₂
  have step : Primrec₂ (fun (_ : List ℕ) (p : ℕ × Position) => update d p.1 p.2) :=
    (next.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact Primrec.list_foldr .id (.const (0, candidates d 0)) step

variable {E : Eval}

private noncomputable def play (sim : Simulation E) (d : ℕ)
    (q : Query) (p : Position) : Option ℕ :=
  if d < p.2.length then none else sim.sim q (pick p.1 p.2)

private noncomputable def arthur (sim : Simulation E) (d : ℕ) : BackArthur :=
  fun qh => Part.some (play sim d qh.1 (replay d qh.2))

private theorem arthur_computable (sim : Simulation E) (d : ℕ) :
    Partrec (arthur sim d) := by
  have step : Primrec₂ (play sim d) := by
    have hn : Primrec (fun p : Query × Position => p.2.1) := Primrec.fst.comp .snd
    have hb : Primrec (fun p : Query × Position => p.2.2) := Primrec.snd.comp .snd
    exact (Primrec.ite (Primrec.nat_lt.comp (.const d) (Primrec.list_length.comp hb))
      (.const none) (sim.prim.comp .fst (pick_prim.comp hn hb))).to₂
  exact (step.comp .fst ((replay_prim d).comp .snd)).to_comp

private theorem cutoff (sim : Simulation E) {q : Query} {K : Set RealCode}
    (hc : IsCompact K) (ht : ∀ x ∈ K, (E q x).Dom) :
    ∃ N, ∀ x ∈ K, ∃ b, sim.sim q (seg x N) = some b := by
  have local_hit (x : K) : ∃ r b, sim.sim q (seg x.val r) = some b := by
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (ht x x.property)
    obtain ⟨r, hr⟩ := (sim.spec q x b).mp hb
    exact ⟨r, b, hr⟩
  choose r b hr using local_hit
  let U (x : K) := cylinder (seg x.val (r x))
  have cover : K ⊆ ⋃ x, U x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_seg.mpr rfl⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun _ => (cylinder_clopen _).isOpen) cover
  refine ⟨s.sup r, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hs hy)
  refine ⟨b x, sim.mono ?_ (hr x)⟩
  rw [← mem_seg.mp hxy]
  exact seg_mono y (Finset.le_sup hx)

private theorem wins (sim : Simulation E) {k : ℕ} (hk : 2 ≤ k)
    {q : Query} {K : Set RealCode} (good : Enough (k-1) K) {N : ℕ}
    (success : ∀ x ∈ K, ∃ b, sim.sim q (seg x N) = some b)
    (h : List ℕ) (n : ℕ) (B : Box) (state : replay (k-1) h = (n, B))
    (valid : Valid K (k-1) n B) (le : n ≤ N) :
    BackWin k E (arthur sim (k-1)) q K h := by
  have hd : 1 ≤ k-1 := by omega
  by_cases more : k-1 < B.length
  · obtain ⟨i, hi⟩ := discard hk valid
    have ask : none ∈ arthur sim (k-1) (q,h) := by
      simp [arthur, state, play, more]
    refine .ask ask i (fun j hj => ?_)
    have step : replay (k-1) (j.val :: h) = (n, B.eraseIdx j.val) := by
      change update (k-1) j.val (replay (k-1) h) = _
      simp [state, update, more]
    exact wins sim hk good success _ n _ step (hi j hj) le
  obtain ⟨x, hx, he⟩ := pick_meets hd valid (le_of_not_gt more)
  cases trial : sim.sim q (seg x n) with
  | some b =>
    have stop : some b ∈ arthur sim (k-1) (q,h) := by
      simp [arthur, state, play, more, he, trial]
    exact .done stop ⟨x, hx, (sim.spec q x b).mpr ⟨n, trial⟩⟩
  | none =>
    have next : n+1 ≤ N := by
      have ne : n ≠ N := by
        rintro rfl
        obtain ⟨b, hb⟩ := success x hx
        rw [hb] at trial
        contradiction
      omega
    have ask : none ∈ arthur sim (k-1) (q,h) := by
      simp [arthur, state, play, more, he, trial]
    refine .ask ask ⟨0, by omega⟩ (fun j _ => ?_)
    have step : replay (k-1) (j.val :: h) = (n+1, candidates (k-1) (n+1)) := by
      change update (k-1) j.val (replay (k-1) h) = _
      simp [state, update, more]
    exact wins sim hk good success _ (n+1) _ step (initial hd good _) next
termination_by (N - n, B.length)
decreasing_by
  · apply Prod.Lex.right
    rw [List.length_eraseIdx, ite_eq_left (by omega : j.val < B.length)]
    omega
  · apply Prod.Lex.left
    omega

end AdviceSearch

namespace CompactGame

/-- A computable adaptive strategy reduces the compact-advice problem to finite
choice with one forbidden label whenever the strict finite-level bounds hold. -/
theorem prob_to_error {ε : ℝ} {k : ℕ} {E : Eval} (sim : Simulation E) (hk : 2 ≤ k)
    (bound : ε < 1 / ((k-1 : ℕ) : ℝ) ∨
      (ε = 1 / ((k-1 : ℕ) : ℝ) ∧ ¬ ∃ r : ℕ, k-1 = 2^r)) :
    ProbToError ε k E := by
  refine ⟨arthur sim (k-1), arthur_computable sim _, fun q K legal => ?_⟩
  have hd : 1 ≤ k - 1 := by omega
  have good : Enough (k-1) K := by
    rcases bound with h | ⟨h, nd⟩
    · exact Or.inl ((sub_lt_sub_left h _).trans_le legal.2.1)
    · exact Or.inr ⟨h ▸ legal.2.1, nd⟩
  obtain ⟨N, full⟩ := cutoff sim legal.1 legal.2.2
  exact wins sim hk good full [] 0 _ rfl (initial hd good 0) (Nat.zero_le _)

end CompactGame
end Positive_Trees
