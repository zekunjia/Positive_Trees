module

public import Positive_Trees.ScheduleFrame

@[expose] public section

namespace Positive_Trees.Schedule

open Packet Packet.Program Comb Forcing

variable {b : ℕ} {p : Plan b}

def Length (n : ℕ) (p : Plan b) := n ≤ p.base.stem.length

theorem dense_length (n : ℕ) (p : Plan b) :
    ∃ q ≤ p, ∀ r ≤ q, Length n r := by
  obtain ⟨q,hq,hn,_⟩ := longer p n
  exact ⟨q,hq,fun _ hr => hn.trans (Stem.length_mono hr)⟩

theorem linked_of_chain {c : ℕ → Plan b} {G : RealCode}
    (hl : ∀ n, Length n (c (n+1))) (hg : ∀ n, (frame b).complete (c n) G) :
    Linked b G := by
  intro i j h
  let r := c (j+2)
  have hj : j < r.base.stem.length := hl (j+1)
  have hi := h.trans hj
  have fits : r.base.complete G := hg (j+2)
  obtain ⟨x,hx⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero r.base.positive.ne'
  rw [fits.1 i hi,fits.1 j hj]
  exact swap (r.turn x hx i hi) (shorter (r.turn x hx j hj).1.symm ((incr b).monotone h))

theorem realize {V : RealCode → Prop} (hf : (frame b).Ensures p V) :
    ∃ G, p.base.complete G ∧ Linked b G ∧ V G := by
  obtain ⟨φ,hφ,hV⟩ := hf
  obtain ⟨c,G,h0,_,_,hl,hg,_,ht⟩ := (frame b).truth_with p
    (fun _ => φ) Length dense_length
  exact ⟨G,h0 ▸ hg 0,linked_of_chain hl hg,hV G ((ht 0).mpr ⟨0,h0.symm ▸ hφ⟩)⟩

theorem scheduled {G : RealCode} {T : Tree}
    (hl : Linked b G) (ht : ∀ i, Path T (row G i)) :
    ∃ y, Scheduled T G y (schedule b) := by
  let y : RealCode := fun r => row G (r+1) r
  have agree (i r : ℕ) (hr : r < schedule b i) : row G i r = y r := by
    let k := i+r+2
    have hs : r < schedule b (r+1) := (Nat.lt_succ_self r).trans_le ((incr b).id_le _)
    exact (seg_eq_iff.mp (hl i k (by unfold k; omega)).1 r hr).trans
      (seg_eq_iff.mp (hl (r+1) k (by unfold k; omega)).1 r hs).symm
  refine ⟨y,incr b,ht,agree,fun i => ?_⟩
  by_contra! he
  exact (hl i (i+1) (Nat.lt_succ_self _)).2
    (seg_eq_iff.mpr fun r hr => (he r hr).trans (agree (i+1) r hr).symm)

theorem generic_many {S : ℕ → Tree} {d : ℕ → ℕ} {O : ℕ → Tapes}
    (ho : ∀ i, (O i).Finite) (p : Plan b)
    (hb : ∀ i (e : Program (O i)) q, q ≤ p →
      ¬ (frame b).Forces (Program.obstruction (S i) (d i) e) q) :
    ∃ G, p.base.complete G ∧ Linked b G ∧
      ∀ i, invariant (S i) (d i + 1) (insert (tape G) (O i)) := by
  choose list hs using fun i => Program.listing (ho i).countable
  let φ (i j : ℕ) := Program.obstruction (S i) (d i) (list i j)
  obtain ⟨c, G, h0, hc, -, hl, hg, -, ht⟩ := (frame b).truth_with p
    (fun n => φ n.unpair.1 n.unpair.2) Length dense_length
  have hcp (n : ℕ) : c n ≤ p := h0 ▸ hc (Nat.zero_le n)
  refine ⟨G,h0 ▸ hg 0,linked_of_chain hl hg, fun i =>
    (Program.invariant_iff (S i) (d i) (O i) G).mpr ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := hs i e
    have h : (φ i j).Holds G := (Program.obstruction_spec _ _ _ G).mpr he
    have truth := ht (Nat.pair i j)
    rw [Nat.unpair_pair] at truth
    obtain ⟨n, hn⟩ := truth.mp h
    exact hb i (list i j) (c n) (hcp n) hn


end Positive_Trees.Schedule
