module

public import Positive_Trees.EndpointComplexity
public import Positive_Trees.EndpointBlocks
public import Positive_Trees.EndpointJoin
public import Positive_Trees.EvenExtractor
public import Positive_Trees.EndpointHalting

@[expose] public section

namespace Positive_Trees

open Fair Sharp Packet.Program Denumerable Nat.Partrec Nat.Partrec.Code

/-- Each real is computable from the other as a single oracle. -/
def SameDegree (X Y : RealCode) : Prop :=
  computes {tape X} Y ∧ computes {tape Y} X

namespace Separator

theorem even_ce {r : ℕ} {Z : RealCode}
    (he : ∀ j, Z j = true ↔ ∃ v < 2^r, v ∈ eval (ofNat Code j) j) :
    ∃ b : ℕ → ℕ → Bool, Computable₂ b ∧ ∀ j, Z j = true ↔ ∃ n, b j n = true := by
  classical
  let R (p : ℕ × ℕ) := ∃ v ∈ List.range (2^r),
    evaln p.2 (ofNat Code p.1) p.1 = some v
  have step : PrimrecRel (fun v (p : ℕ × ℕ) =>
      evaln p.2 (ofNat Code p.1) p.1 = some v) := by
    have i : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
    exact Primrec.eq.comp (primrec_evaln.comp
      ((((Primrec.snd.comp .snd).pair ((Primrec.ofNat Code).comp i))).pair i))
      (Primrec.option_some.comp .fst)
  have hp : PrimrecPred R := step.exists_mem_list.comp (.const (List.range (2^r))) .id
  refine ⟨fun j n => decide (R (j,n)), hp.decide.to_comp, ?_⟩
  intro j
  rw [he]
  simp only [R, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨v, hv, hh⟩
    obtain ⟨n, hn⟩ := evaln_complete.mp hh
    exact ⟨n, v, hv, hn⟩
  · rintro ⟨n, v, hv, hh⟩
    exact ⟨v, hv, evaln_sound hh⟩

theorem compute_even {O : Tapes} {r : ℕ} {Z : RealCode}
    (hk : computes O halting)
    (he : ∀ j, Z j = true ↔ ∃ v < 2^r, v ∈ eval (ofNat Code j) j) : computes O Z := by
  obtain ⟨_, hb, hz⟩ := even_ce he
  exact computes_of_ce hk hb hz

theorem join_degree {X Z : RealCode} (hx : computes {tape Z} (fun j => X (2*j)))
    (hz : ∀ j, X (2*j+1) = Z j) : SameDegree X Z := by
  have self (y : RealCode) : Total {tape y} (fun j => (y j).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  constructor
  · have hp : Primrec (fun i : ℕ => 2*i+1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)
    apply Nat.RecursiveIn.of_eq ((self X).comp (.prim hp))
    intro j
    simp only [tape, hz]
  · have he : Total {tape Z} (fun i => (X (2*i)).toNat) := hx
    have hi : Total {tape Z} (fun i => i / 2) :=
      Total.prim (Primrec.nat_div.comp .id (.const 2))
    have p : Primrec (fun k : ℕ => if k.unpair.1 % 2 = 0 then k.unpair.2.unpair.1
        else k.unpair.2.unpair.2) := by
      have u := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
      exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
        (Primrec.fst.comp .unpair) (.const 2)) (.const 0))
        (Primrec.fst.comp u) (Primrec.snd.comp u)
    apply Nat.RecursiveIn.of_eq ((Total.prim p).comp ((Total.prim .id).pair
      ((he.comp hi).pair ((self Z).comp hi))))
    intro j
    simp only [tape, id, Nat.unpair_pair]
    split
    · rw [show 2 * (j / 2) = j by omega]
    · rw [← hz, show 2 * (j / 2) + 1 = j by omega]

end Separator

/-- Every Π⁰₂ set computing the halting problem is realized up to Turing
equivalence at a dyadic endpoint, with just one extractor. -/
theorem realize_endpoint_degree {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r)
    {Z : RealCode} (hz : IsPi02 Z) (hk : computes {tape Z} halting) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) Z ∧
      ∃ p : Packet.Program ∅, ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ComputesDNC d y p := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨c, hc, ht, hm, heven, hodd⟩ := assemble_rows r hz
  refine ⟨c, hc, ht, hm, Separator.join_degree ?_ ?_, even_extractor r heven⟩
  · apply Separator.compute_even (r := r) hk
    intro j
    rw [endpointRows_spec (2^r) c (2*j), heven, block_measure]
  · intro j
    exact Bool.eq_iff_iff.mpr ((endpointRows_spec _ c _).trans (hodd j))

theorem degree_trans {X Y Z : RealCode} (h : SameDegree X Y) (g : SameDegree Y Z) :
    SameDegree X Z := by
  constructor
  · apply Nat.RecursiveIn.subst g.1
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact h.1
  · apply Nat.RecursiveIn.subst h.2
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact g.2

/-- The possible degrees of the exact-threshold rows of covered uniformly
computable sequences are precisely the Π⁰₂ degrees above or equal to 0′. -/
theorem endpoint_degree_iff {d : ℕ} (hd : 2 ≤ d) (hp : ∃ r : ℕ, d = 2^r) (A : RealCode) :
    (∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ j, Closed (unpack (c j))) ∧
      (∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) ∧
      SameDegree (endpointRows d c) A ∧
      ∃ ps : List (Packet.Program ∅), ∀ y : RealCode,
        (∀ j, Path (unpack (c j)) (row y j)) → ∃ p ∈ ps, ComputesDNC d y p) ↔
    ∃ Z : RealCode, IsPi02 Z ∧ computes {tape Z} halting ∧ SameDegree Z A := by
  constructor
  · rintro ⟨c, hc, ht, hm, hdeg, ps, h⟩
    exact ⟨_, endpoint_rows_pi02 hd hc ht hm,
      Separator.endpoint_computes_halting hd hc ht hm ps h, hdeg⟩
  · rintro ⟨Z, hz, hk, he⟩
    obtain ⟨c, hc, ht, hm, hdeg, p, h⟩ := realize_endpoint_degree hd hp hz hk
    exact ⟨c, hc, ht, hm, degree_trans hdeg he, [p], fun y hy => ⟨p, by simp, h y hy⟩⟩

end Positive_Trees
