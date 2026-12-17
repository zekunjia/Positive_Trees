module

public import Positive_Trees.EffectiveComb
public import Positive_Trees.RandomStep

@[expose] public section

namespace Positive_Trees

open MeasureTheory

/-- The nodes are precisely the prefixes of the paths. -/
def Pruned (U : Tree) : Prop :=
  Closed U ∧ ∀ s, U s → ∃ x, Path U x ∧ x ∈ cylinder s

/-- The first clause concerns a uniform bound. In the second, the index of
the covering path class may depend on the path. -/
def ProperAvoids (S : ℕ → Tree) (O : Tapes) : Prop :=
  ∀ r, computes O r →
    (Pruned (unpack r) → (∃ i, ∀ x, Path (unpack r) x → Path (S i) x) →
      (derived {x | Path (unpack r) x}).Finite) ∧
    (Perfect (unpack r) → ¬ ∀ x, Path (unpack r) x → ∃ i, Path (S i) x)

/-- An effectively proper source with one accumulation path, lying in one
fixed class, with avoidance both alone and joined to a typical fair real. -/
structure ProperSource (S : ℕ → Tree) (f : RealCode) : Prop where
  pruned : Pruned (unpack f)
  infinite : {x | Path (unpack f) x}.Infinite
  effective : ∃ a : ℕ → ℕ, Primrec a ∧ (∀ m, ∃ N, ∀ n ≥ N, m < a n) ∧
    ∀ n, a n ≤ width (unpack f) n
  bounded : ∃ i, ∀ s, unpack f s → S i s
  unique : ∃ y, derived {x | Path (unpack f) x} = {y}
  avoids : ProperAvoids S {tape f}
  almost_everywhere : ∀ᵐ R ∂Fair.μ, ProperAvoids S (insert (tape R) {tape f})

namespace ProperSource

open List

/-- A countable cover by path sets contains a whole nonempty relative cylinder.
No effective selection of the cylinder is required. -/
theorem cylinder_of_cover {U : Tree} (hu : Perfect U) {S : ℕ → Tree}
    (cover : ∀ x, Path U x → ∃ i, Path (S i) x) :
    ∃ s, U s ∧ ∃ i, ∀ x, Path U x → x ∈ cylinder s → Path (S i) x := by
  by_contra! h
  let A := {s : Word // U s}
  have step (i : ℕ) (s : A) : ∃ t : A, cylinder t.val ⊆ cylinder s.val ∧
      ∀ x ∈ cylinder t.val, ¬ Path (S i) x := by
    obtain ⟨x, hx, hc, hn⟩ := h s.val s.property i
    obtain ⟨n, hn⟩ := not_forall.mp hn
    let m := max s.val.length n
    refine ⟨⟨seg x m, hx m⟩, cyl_anti ?_, fun z hz hp => hn ?_⟩
    · have eq : seg x s.val.length = s.val := hc
      exact eq ▸ seg_mono x (le_max_left s.val.length n)
    · rw [← mem_seg.mp (cyl_anti (seg_mono x (le_max_right s.val.length n)) hz)]
      exact hp n
  choose nextNode smaller miss using step
  let a : ℕ → A := Nat.rec ⟨[], hu.1⟩ nextNode
  let K (i : ℕ) := {x | Path U x} ∩ cylinder (a i).val
  have hc (i) : IsClosed (K i) :=
    (Fair.compact_paths U).isClosed.inter (Fair.cylinder_clopen _).isClosed
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun i => Set.inter_subset_inter_right _ (smaller i (a i)))
    (fun i => hu.through (a i).property) (hc 0).isCompact hc
  obtain ⟨i, hi⟩ := cover x (Set.mem_iInter.mp hx 0).1
  exact miss i (a i) x (Set.mem_iInter.mp hx (i+1)).2 hi

private def below (U : Tree) (s : Word) : Tree :=
  fun t => U t ∧ (s <+: t ∨ t <+: s)

private theorem below_perfect {U : Tree} (hu : Perfect U) {s : Word} (hs : U s) :
    Perfect (below U s) := by
  refine ⟨⟨hu.1, Or.inr nil_prefix⟩, ?_, ?_⟩
  · rintro u v p ⟨hv, h | h⟩
    · exact ⟨hu.2.1 p hv, prefix_or_prefix_of_prefix h p⟩
    · exact ⟨hu.2.1 p hv, Or.inr (p.trans h)⟩
  · rintro u ⟨hu', h⟩
    have : ∃ v, U v ∧ u <+: v ∧ s <+: v := by
      rcases h with p | p
      · exact ⟨u, hu', prefix_refl _, p⟩
      · exact ⟨s, hs, p, prefix_refl _⟩
    obtain ⟨v, hv, pu, ps⟩ := this
    obtain ⟨t, pt, hl, hr⟩ := hu.2.2 _ hv
    exact ⟨t, pu.trans pt, ⟨hl, Or.inl (prefix_append_of_prefix (ps.trans pt))⟩,
      hr, Or.inl (prefix_append_of_prefix (ps.trans pt))⟩

private theorem below_computable {O : Tapes} {r : RealCode} (hr : computes O r) (s : Word) :
    ∃ q, computes O q ∧ unpack q = below (unpack r) s := by
  have hp : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  let ok (n : ℕ) := s <+: Search.word n ∨ Search.word n <+: s
  have hok : PrimrecPred ok :=
    (hp.comp (.const s) Search.pr_word).or (hp.comp Search.pr_word (.const s))
  let q (n : ℕ) := if s <+: Search.word n ∨ Search.word n <+: s then r n else false
  refine ⟨q, ?_, ?_⟩
  · have read : Total O (fun n => (r n).toNat) := hr
    have mask : Primrec (fun n : ℕ => if ok n.unpair.1 then n.unpair.2 else 0) :=
      Primrec.ite (hok.comp (Primrec.fst.comp .unpair)) (Primrec.snd.comp .unpair) (.const 0)
    apply Nat.RecursiveIn.of_eq ((Total.prim mask).comp ((Total.prim .id).pair read))
    intro n
    simp only [Nat.unpair_pair, id, tape, q, ok]
    split <;> rfl
  · funext t
    simp [unpack, q, below, and_comm]

theorem avoids_of_invariants {S : ℕ → Tree} {O : Tapes}
    (hi : ∀ i, Packet.invariant (S i) 1 O) : ProperAvoids S O := by
  intro r hr
  constructor
  · rintro ⟨hc, hp⟩ ⟨i, sub⟩
    refine Packet.rank (hi i) r hr hc ?_ hp
    intro s hs
    obtain ⟨x, hx, hc⟩ := hp s hs
    exact (show seg x s.length = s from hc) ▸ sub x hx s.length
  · intro hu cover
    obtain ⟨s, hs, i, sub⟩ := cylinder_of_cover hu cover
    obtain ⟨q, hq, eq⟩ := below_computable hr s
    apply Packet.excludes (hi i) q hq
    rw [eq]
    have perfect := below_perfect hu hs
    refine ⟨?_, perfect⟩
    intro t ht
    obtain ⟨x, hx, hc⟩ := perfect.through ht
    have mem : x ∈ cylinder s := by
      rcases (hx s.length).2 with h | h
      · exact (h.eq_of_length (seg_length _ _).symm).symm
      · exact h.eq_of_length (seg_length _ _)
    exact (show seg x t.length = t from hc) ▸ sub x (fun n => (hx n).1) mem t.length

private theorem reduce {S : ℕ → Tree} {O V : Tapes} (ha : ProperAvoids S O)
    (h : ∀ f ∈ V, Nat.RecursiveIn O f) : ProperAvoids S V :=
  fun r hr => ha r (Nat.RecursiveIn.subst hr h)

end ProperSource

/-- Simultaneous preservation at depth one transfers to the tree of row
prefixes, without using the spine as an oracle. -/
theorem proper_of_scheduled {S : ℕ → Tree} {k b : ℕ} {g y : RealCode}
    (hs : Scheduled (S k) g y (Comb.schedule b))
    (hi : ∀ i, Packet.invariant (S i) 1 {tape g}) :
    ∃ f, ProperSource S f := by
  obtain ⟨f, hf, eq⟩ := Comb.tree_computes hs
  refine ⟨f, ?_⟩
  constructor
  · rw [eq]
    exact ⟨Comb.closed g, fun _ => Comb.pruned⟩
  · rw [eq]
    exact Comb.infinite_paths hs
  · rw [eq]
    exact Comb.effectively_proper hs
  · rw [eq]
    exact ⟨k, fun _ => Comb.sub hs⟩
  · rw [eq]
    exact ⟨y, Comb.unique_accumulation hs⟩
  · apply ProperSource.reduce (ProperSource.avoids_of_invariants hi)
    rintro _ rfl
    exact hf
  · have ht : Packet.RealTapes {tape g} := by
      rintro _ rfl
      exact ⟨g, rfl⟩
    filter_upwards [ae_all_iff.mpr fun i =>
      RandomInvariant.step (Set.finite_singleton _) ht (hi i)] with R hR
    apply ProperSource.reduce (ProperSource.avoids_of_invariants hR)
    rintro u (rfl | hu)
    · exact .oracle _ (Set.mem_insert _ _)
    · obtain rfl := Set.mem_singleton_iff.mp hu
      exact cone_mono (Set.subset_insert _ _) hf

end Positive_Trees
