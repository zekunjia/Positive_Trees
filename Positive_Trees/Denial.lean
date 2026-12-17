module

public import Positive_Trees.Cutoff
public import Positive_Trees.MixtureStem
public import Positive_Trees.FailureTree
public import Positive_Trees.BadFormula

@[expose] public section
namespace Positive_Trees.Packet

open MeasureTheory Fair Forcing Mixture

variable {O : Tapes} {e : Program O} {r : Stem} {H : Set RealCode}
  {a : ℝ} {t p q n d : ℕ}

def blockedOn (L : RealCode → Prop) (e : Program O) (r : Stem) (U : Class) (t p q n : ℕ) : Family :=
  fun H => ∃ K ∈ U, ∀ G, Fits r.stem K G → L G → ¬test (e.canonical G) H t p q n 0

theorem blockedOn_mix {P : RealCode → Prop} {s : ℕ} (h : ∀ N, ∃ L ≥ N,
    fails d (after (blockedOn P e r (r.Eligible a) t p q n) s L) H) :
    ∃ M : Mixture, All (r.Eligible a) M ∧ ∀ U, M.frequent U →
      ∀ N, ∃ L ≥ N, fails d (after (blockedOn P e r U t p q n) s L) H := by
  classical
  choose l hl hd using h
  have sub (j : ℕ) : ∃ M : Mixture, All (r.Eligible a) M ∧
      ∀ U k, many U k M → fails d (after (blockedOn P e r U t p q n) s (l j)) H := by
    apply (hd j).mix (r.Eligible a) (fun U _ => after (blockedOn P e r U t p q n) s (l j))
    rintro V ⟨A,hA,K,hK,hb⟩
    refine ⟨.leaf (fun _ : Unit => K),fun _ => hK,
      fun U k hk => ⟨A,hA,K,?_,hb⟩⟩
    by_contra hn
    simp [many, Mixture.count,hn] at hk
  choose M hm hg using sub
  refine ⟨.node M,hm,?_⟩
  rintro U ⟨k,hk⟩ N
  obtain ⟨j,hj,hk'⟩ := hk N
  exact ⟨l j,hj.trans (hl j),hg j U k hk'⟩

def blocked (e : Program O) (r : Stem) (U : Class) (t p q n : ℕ) : Family :=
  fun H => ∃ K ∈ U, ∀ G, Fits r.stem K G → ¬test (e.canonical G) H t p q n 0

theorem blockedOn_true (e : Program O) (r : Stem) (U : Class) (t p q n : ℕ) :
    blockedOn (fun _ => True) e r U t p q n = blocked e r U t p q n := by
  funext H
  simp [blockedOn, blocked]

theorem blocked_mix {s : ℕ} (h : ∀ N, ∃ L ≥ N,
    fails d (after (blocked e r (r.Eligible a) t p q n) s L) H) :
    ∃ M : Mixture, All (r.Eligible a) M ∧ ∀ U, M.frequent U →
      ∀ N, ∃ L ≥ N, fails d (after (blocked e r U t p q n) s L) H := by
  simpa only [blockedOn_true] using
    (blockedOn_mix (P := fun _ => True) (e := e) (r := r) (a := a) (t := t)
      (p := p) (q := q) (n := n) (d := d) (s := s) (H := H) (by simpa only [blockedOn_true] using h))

theorem no_failure (ha : 0 < a)
    (hf : Stem.frame.Ensures r (fun G => test (e.canonical G) H t p q n d))
    (h : fails d (blocked e r (r.Eligible a) t p q n) H) : False := by
  induction d generalizing a r H with
  | zero =>
    obtain ⟨K,⟨hs,hc,hk⟩,he⟩ := h
    obtain ⟨G,hG,ht⟩ := (hf.mono (r.restrict_le K hs hc (ha.trans_le hk))).realize
    exact he G hG ht
  | succ d ih =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨M,hm,hf'⟩ := blocked_mix hs
    obtain ⟨u,hu,hcompat⟩ := Stem.refine_mix ha M hm
    let goal := fun (N : ℕ) (G : RealCode) => ∀ L ≥ N,
      ∀ A : Finset (Hit.Group L), A.card ≤ s → test (e.canonical G) (Hit.remove H A) t p q n d
    have defn (N : ℕ) : Definable (goal N) := by
      unfold goal
      apply Definable.all
      intro L
      apply Definable.imp (.const _)
      apply Definable.all
      intro A
      exact Definable.imp (.const _) (definable_test e.canonical_definable _ _ _ _ _ _)
    have hex : Stem.frame.Ensures u (fun G => ∃ N, goal N G) :=
      (hf.mono hu).imp fun G hG => hG s
    obtain ⟨v,hv,N,hv'⟩ := hex.cutoff defn
    obtain ⟨L,hL,hfail⟩ := hf' _ (hcompat v hv) N
    obtain ⟨A,ha',hA⟩ := hfail.fix
    have hb : 0 < a/4 * μ.real v.pool := mul_pos (div_pos ha (by norm_num)) v.positive
    apply ih hb (hv'.imp (fun G he => he L hL A ha'))
    apply hA.mono
    rintro V ⟨K,⟨hK,hμ,he⟩,hk⟩
    exact ⟨K ∩ v.pool,⟨Set.inter_subset_right,hK.inter v.compact,hμ⟩,
      fun G hG => hk G (he G hG)⟩

end Positive_Trees.Packet
