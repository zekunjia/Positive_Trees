module

public import Positive_Trees.ScheduleGeneric

@[expose] public section

namespace Positive_Trees.Schedule

open Packet Fair MeasureTheory Forcing Mixture

variable {b : ℕ} {p : Plan b} {a : ℝ}

def Ample (p : Plan b) (a : ℝ) :=
  rate p.base.stem.length * vol b p.base.stem.length < a / 2

theorem ample_long (p : Plan b) (c : ℝ) (hc : 0 < c) :
    ∃ r ≤ p, Ample r (c * μ.real r.base.pool) := by
  obtain ⟨m,_,hm⟩ := small 0 (show 0 < c/4 by positivity)
  obtain ⟨r,hr,hn,hs⟩ := longer p m
  refine ⟨r,hr,?_⟩
  unfold Ample
  have hl := mul_lt_mul_of_pos_right ((rate_anti hn).trans_lt hm)
    (vol_pos b r.base.stem.length)
  unfold Strong at hs
  linarith only [hl,mul_lt_mul_of_pos_left hs hc, mul_pos hc (vol_pos b r.base.stem.length)]

theorem refine_mix (ha : 0 < a) (hw : Ample p a) (M : Mixture)
    (hm : All (p.base.Eligible a) M) :
    ∃ q ≤ p, ∀ r ≤ q, M.frequent (p.base.Compatible r.base a) := by
  obtain ⟨u,hu,he,hp,hc⟩ := Stem.refine_mix_size ha M hm
  obtain ⟨q,hq,eq⟩ := reduced p hu he (lt_of_lt_of_le hw hp)
  refine ⟨q,hq, fun r hr => hc _ ?_⟩
  rwa [← eq]

variable {O : Tapes} {e : Program O} {r : Plan b} {H : Set RealCode}
  {t u q n d : ℕ}

theorem no_failure (ha : 0 < a) (hr : Ample r a)
    (hf : (frame b).Ensures r (fun G => test (e.canonical G) H t u q n d))
    (h : fails d (blockedOn (Linked b) e r.base (r.base.Eligible a) t u q n) H) : False := by
  induction d generalizing a r H with
  | zero =>
    obtain ⟨K,⟨hs,hc,hk⟩,he⟩ := h
    have hp := ha.trans_le hk
    obtain ⟨v,hv,eq⟩ := reduced r (r.base.restrict_le K hs hc hp) rfl
      (lt_of_lt_of_le hr ((half_lt_self ha).le.trans hk))
    obtain ⟨G,hG,hl,ht⟩ := realize (hf.mono hv)
    rw [eq] at hG
    exact he G hG hl ht
  | succ d ih =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨M,hm,hf'⟩ := blockedOn_mix hs
    obtain ⟨w,hw,hcompat⟩ := refine_mix ha hr M hm
    let goal := fun (N : ℕ) (G : RealCode) => ∀ L ≥ N,
      ∀ A : Finset (Hit.Group L), A.card ≤ s → test (e.canonical G) (Hit.remove H A) t u q n d
    have defn (N : ℕ) : Definable (goal N) := by
      unfold goal
      apply Definable.all
      intro L
      apply Definable.imp (.const _)
      apply Definable.all
      intro A
      exact Definable.imp (.const _) (definable_test e.canonical_definable _ _ _ _ _ _)
    have hex : (frame b).Ensures w (fun G => ∃ N, goal N G) :=
      (hf.mono hw).imp fun G hG => hG s

    obtain ⟨z,hz,N,hz'⟩ := hex.cutoff defn
    obtain ⟨v,hv,amp⟩ := ample_long z (a/4) (by positivity)
    obtain ⟨L,hL,hfail⟩ := hf' _ (hcompat v (hv.trans hz)) N
    obtain ⟨A,ha',hA⟩ := hfail.fix
    have hb := mul_pos (show 0 < a/4 by positivity) v.base.positive
    apply ih hb amp ((hz'.mono hv).imp (fun G he => he L hL A ha'))
    apply hA.mono
    rintro V ⟨K,⟨hK,hμ,he⟩,hk⟩
    exact ⟨K ∩ v.base.pool,⟨Set.inter_subset_right,hK.inter v.base.compact,hμ⟩,
      fun G hG => hk G (he G hG)⟩

theorem cannot_pass {w : Plan b} {E : Family} (ha : 0 < a) (hw : Ample w a)
    (hE : ¬ passes E d)
    (hr : ∀ V, ¬ E V → ∃ K ∈ w.base.Eligible a,
      ∀ G, Fits w.base.stem K G → Linked b G → ¬ e.canonical G V)
    (hf : (frame b).Ensures w (fun G => passes (e.canonical G) (d+1))) : False := by
  unfold passes at hE
  push Not at hE
  obtain ⟨t,ht,i,j,hp,_,hE⟩ := hE
  obtain ⟨M,hm,hbad⟩ := missed_mix hr ht hp hE
  obtain ⟨u,hu,hcomp⟩ := refine_mix ha hw M hm
  obtain ⟨B,hb,hb'⟩ := denominator ha
  let goal := fun (N : ℕ) (G : RealCode) =>
    ∀ m ≥ N, test (e.canonical G) ∅ (2*t) 1 B m (d+1)
  have defn (N : ℕ) : Definable (goal N) := by
    apply Definable.all
    intro m
    exact Definable.imp (.const _) (definable_test e.canonical_definable _ _ _ _ _ _)
  have hex : (frame b).Ensures u (fun G => ∃ N, goal N G) :=
    (hf.mono hu).imp fun G hG => hG (2*t) (by omega) 1 B (by decide) hb

  obtain ⟨z,hz,m,htest⟩ := hex.cutoff defn
  let c := a / 4 / 2 / 2 ^ Fintype.card (Hit.Group m → Fin (2*t))
  obtain ⟨v,hv,amp⟩ := ample_long z c (by unfold c; positivity)
  obtain ⟨k,hk⟩ := hcomp v (hv.trans hz)
  obtain ⟨s,hs⟩ := coarse_failure (L := Linked b) (e := e) (w := w.base)
    (r := v.base) (q := j) (k := k) m ht hp ha hb'
  have hpos : 0 < mass a v.base t m := by
    unfold mass
    exact mul_pos (by positivity) v.base.positive
  apply no_failure hpos amp ((htest.mono hv).imp (fun G h => h m le_rfl))
  refine ⟨s,fun N => ?_⟩
  obtain ⟨n,hn,hfail⟩ := hbad _ k hk (max N m)
  exact ⟨n,(le_max_left _ _).trans hn,hfail.mono (hs n ((le_max_right _ _).trans hn))⟩

end Positive_Trees.Schedule
