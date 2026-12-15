module

public import Positive_Trees.Stem
public import Positive_Trees.Canonical
public import Positive_Trees.OpenProgram

@[expose] public section

open Topology

namespace Positive_Trees

theorem Packet.Program.canonical_open {O : Tapes} (e : Program O) (V : Set RealCode) :
    ∀ G, e.canonical G V → ∃ n, ∀ Y, seg Y n = seg G n → e.canonical Y V := by
  rintro G ⟨a, ha, hv, i, hi⟩
  obtain ⟨n, hn⟩ := e.run_open _ _ G hi
  exact ⟨n, fun Y he => ⟨a, ha, hv, i, hn Y he⟩⟩

namespace Stem

private theorem match_rows {p : Stem} {G : RealCode}
    (hg : ∀ i (hi : i < p.stem.length), row G i = p.stem[i])
    (ht : ∀ i ≥ p.stem.length, ∀ U ∈ 𝓝 (row G i), 0 < Fair.μ.real (p.pool ∩ U))
    (n l : ℕ) :
    ∃ w : List RealCode, w.length = l ∧ p.side w ∧ (∀ x ∈ w, x ∈ p.pool) ∧
      ∀ i (hi : i < (p.stem ++ w).length), seg (p.stem ++ w)[i] n = seg (row G i) n := by
  induction l with
  | zero =>
    refine ⟨[], rfl, p.start, by simp, ?_⟩
    simp only [List.append_nil]
    exact fun i hi => congrArg (fun x => seg x n) (hg i hi).symm
  | succ l ih =>
    obtain ⟨w, hl, hs, hm, he⟩ := ih
    let j := (p.stem ++ w).length
    have hj : p.stem.length ≤ j := by simp [j]
    have hu := (Fair.cylinder_clopen (seg (row G j) n)).isOpen.mem_nhds (mem_seg.mpr rfl)
    obtain ⟨x, ⟨hx, hv⟩, hy⟩ := choose_ae (ht j hj _ hu) (p.next w hs)
    refine ⟨w ++ [x], by simp [hl], hy hx, ?_, ?_⟩
    · intro y h
      rcases List.mem_append.mp h with hw | hw
      · exact hm y hw
      · simpa only [List.mem_singleton.mp hw] using hx
    rw [← List.append_assoc]
    intro i hi
    by_cases hij : i < j
    · rw [List.getElem_append_left hij]
      exact he i hij
    have eq : i = j := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    subst i
    rw [List.getElem_append_right (le_refl j)]
    simpa [j] using mem_seg.mp hv

/-- An open fact witnessed by rows in the support of the pool can be secured
by a finite extension, even in the presence of the stem's almost-sure side conditions. -/
theorem open_refinement {p : Stem} {V : RealCode → Prop}
    (hopen : ∀ G, V G → ∃ n, ∀ Y, seg Y n = seg G n → V Y) {G : RealCode} (h : V G)
    (hg : ∀ i (hi : i < p.stem.length), row G i = p.stem[i])
    (ht : ∀ i ≥ p.stem.length, ∀ U ∈ 𝓝 (row G i), 0 < Fair.μ.real (p.pool ∩ U)) :
    ∃ q ≤ p, ∀ Y, q.complete Y → V Y := by
  obtain ⟨n, hn⟩ := hopen G h
  obtain ⟨w, hl, hs, hm, he⟩ := match_rows hg ht n n
  obtain ⟨q, hq, heq⟩ := p.extend w hm hs
  refine ⟨q, hq, ?_⟩
  intro Y hy
  unfold complete at hy
  rw [heq] at hy
  apply hn Y
  apply seg_ext
  intro i hi
  have hleft : i.unpair.1 < (p.stem ++ w).length := by
    rw [List.length_append, hl]
    exact (Nat.unpair_left_le i).trans_lt (hi.trans_le (Nat.le_add_left _ _))
  have hright := (Nat.unpair_right_le i).trans_lt hi
  have hrow : seg (row Y i.unpair.1) n = seg (row G i.unpair.1) n := by
    rw [hy.1 _ hleft, he _ hleft]
  simpa only [row, Nat.pair_unpair] using seg_eq_iff.mp hrow _ hright

end Stem

end Positive_Trees
