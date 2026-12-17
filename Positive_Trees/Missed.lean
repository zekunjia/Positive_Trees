module

public import Mathlib.Tactic.Positivity

public import Positive_Trees.Denial
public import Positive_Trees.Coarsen
public import Positive_Trees.Overlap

/-! An enumeration failing the test at depth d prevents the new program from being
forced to pass at depth d + 1 when omissions admit uniformly large restrictions. -/

@[expose] public section
namespace Positive_Trees.Packet

open MeasureTheory Fair Forcing Mixture

variable {O : Tapes} {e : Program O} {w : Stem} {E : Family} {a : ℝ}
  {t p q d : ℕ} {L : RealCode → Prop}

def missed (L : RealCode → Prop) (e : Program O) (w : Stem) (t p q n : ℕ) (U : Class) (k : ℕ) :
    Family := fun H =>
  ∃ (C : RealCode → Fin t) (D : Finset (Hit.Group n → Fin t)),
    Coloring C ∧ p * t^(2^n) ≤ q * (k * D.card) ∧
    ∀ z ∈ D, ∃ K ∈ U, ∀ G, Fits w.stem K G → L G → ¬ e.canonical G (selection H C z)

theorem missed_mix
    (hr : ∀ V, ¬ E V → ∃ K ∈ w.Eligible a, ∀ G, Fits w.stem K G → L G → ¬ e.canonical G V)
    (ht : 2 ≤ t) (hp : 0 < p)
    (hf : ∀ N, ∃ n ≥ N, ¬test E ∅ t p q n d) :
    ∃ M : Mixture, All (w.Eligible a) M ∧
      ∀ U k, many U k M → ∀ N, ∃ n ≥ N, fails d (missed L e w t p q n U k) ∅ := by
  classical
  choose n hn hfail using hf
  have sub (j : ℕ) : ∃ M : Mixture, All (w.Eligible a) M ∧
      ∀ U k, many U k M → fails d (missed L e w t p q (n j) U k) ∅ := by
    apply (fails.of_test (hfail j)).mix (w.Eligible a) (missed L e w t p q (n j))
    intro H h
    rw [test] at h
    push Not at h
    obtain ⟨C,hc,he⟩ := h
    let D := failure E H (n j) C
    have pos : 0 < D.card := by
      by_contra! h0
      change p * t^(2^(n j)) ≤ q * D.card at he
      rw [Nat.eq_zero_of_le_zero h0,mul_zero] at he
      exact (Nat.not_lt_of_le he) (Nat.mul_pos hp (pow_pos (by omega) _))
    have : Nonempty D := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp pos)
    have hv (z : D) : ¬ E (selection H C z.val) := (Finset.mem_filter.mp z.property).2
    choose K hk hb using fun z : D => hr _ (hv z)
    refine ⟨.leaf K,hk,?_⟩
    intro U k hU
    let Z := Finset.univ.filter (fun i => K i ∈ U)
    let Z' := Z.image (fun i : D => i.val)
    have hz : Z'.card = Z.card := Finset.card_image_of_injective _ Subtype.val_injective
    refine ⟨C,Z',hc,he.trans (Nat.mul_le_mul_left _ ?_),?_⟩
    · rw [hz]
      change Fintype.card D ≤ k * Z.card at hU
      rwa [Fintype.card_coe] at hU
    · intro z hZ
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hZ
      exact ⟨K i,(Finset.mem_filter.mp hi).2,hb i⟩
  choose M hm hg using sub
  refine ⟨.node M,hm,fun U k hk N => ?_⟩
  obtain ⟨j,hj,hj'⟩ := hk N
  exact ⟨n j,hj.trans (hn j),hg j U k hj'⟩

theorem denominator (ha : 0 < a) :
    ∃ b : ℕ, 1 < b ∧ 1 ≤ (b : ℝ) * (a/4/2) := by
  have hp : 0 < a/4/2 := half_pos (div_pos ha (by norm_num))
  obtain ⟨b,hb⟩ := exists_nat_gt (max 1 (1/(a/4/2)))
  exact ⟨b, by exact_mod_cast (le_max_left _ _).trans_lt hb,
    (div_le_iff₀ hp).mp ((le_max_right _ _).trans hb.le)⟩

private theorem fraction {k n m : ℕ} (hp : 0 < p)
    (h : p * t^(2^n) ≤ q * (k*m)) :
    (1 : ℚ) / (↑(q*k) + 1) * (t : ℚ)^(2^n) ≤ m := by
  have h₀ := (Nat.le_mul_of_pos_left (t^(2^n)) hp).trans h
  rw [← Nat.mul_assoc] at h₀
  have h₁ : t^(2^n) ≤ m * (q*k+1) := by
    rw [Nat.mul_comm m,Nat.succ_mul]
    exact h₀.trans (Nat.le_add_right _ _)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact_mod_cast h₁

noncomputable def mass (a : ℝ) (r : Stem) (t m : ℕ) :=
  a / 4 / 2 / 2 ^ Fintype.card (Hit.Group m → Fin (2*t)) * μ.real r.pool

theorem coarse_failure {r : Stem} {k b : ℕ} (m : ℕ)
    (ht : 2 ≤ t) (hp : 0 < p) (ha : 0 < a) (hb : 1 ≤ (b : ℝ) * (a/4/2)) :
    ∃ s, ∀ n ≥ m, ∀ H, missed L e w t p q n (w.Compatible r a) k H →
      after (blockedOn L e r (r.Eligible (mass a r t m)) (2*t) 1 b m) s n H := by
  classical
  obtain ⟨s,hs⟩ := coarsen ht m
    (show (0 : ℚ) < 1 / (↑(q*k) + 1) from by positivity)
  refine ⟨s,?_⟩
  rintro n hn H ⟨C,D,hC,hD,hz⟩
  obtain ⟨A,C',hA,hC',hall⟩ := hs n hn D (fraction hp hD) C hC
  let B := Hit.Group m → Fin (2*t)
  have : NeZero (2*t) := ⟨by omega⟩
  have each (u : B) : ∃ K ∈ w.Compatible r a, ∀ G,
      Fits w.stem K G → L G → ¬ e.canonical G (selection (Hit.remove H A) C' u) := by
    obtain ⟨z,hm,hsub⟩ := hall u
    obtain ⟨K,hK,hf⟩ := hz _ hm
    refine ⟨K,hK,?_⟩
    rintro G hG hL ⟨a',hu,hs',hr⟩
    exact hf G hG hL ⟨a',hu,hs'.trans (hsub H),hr⟩
  choose K hK hdeny using each
  obtain ⟨I,J,hJ,hc,hi,hj,hsub⟩ := r.overlap K (fun i => (hK i).1)
    (div_pos ha (by norm_num)) (fun i => (hK i).2.1)
  refine ⟨A,hA,J,⟨hJ,hc,hj⟩,?_⟩
  intro G hG hL test'
  have sub : I ⊆ failure (e.canonical G) (Hit.remove H A) m C' := by
    intro i he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeny i G ((hK i).2.2 G ?_) hL⟩
    exact ⟨hG.1,fun j h => ⟨hsub i he (hG.2 j h),hJ (hG.2 j h)⟩⟩
  have hh : (Fintype.card B : ℝ) ≤ b * (I.card : ℝ) := by
    calc
      _ ≤ (b * (a/4/2)) * Fintype.card B :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hb
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  have hl : Fintype.card B ≤ b * I.card := by exact_mod_cast hh
  rw [show Fintype.card B = (2*t)^(2^m) from Hit.card_vectors m (2*t)] at hl
  have lt := test' C' hC'
  rw [one_mul] at lt
  exact lt.not_ge (hl.trans (Nat.mul_le_mul_left b (Finset.card_le_card sub)))

/-- If the old enumeration fails its eventual tests and every omitted clopen
can be avoided on a uniformly large compact restriction, the new enumeration
cannot be forced to pass the next tests. -/
theorem cannot_pass (ha : 0 < a) (hE : ¬ passes E d)
    (hr : ∀ V, ¬ E V → ∃ K ∈ w.Eligible a, ∀ G, Fits w.stem K G → ¬ e.canonical G V)
    (hf : Stem.frame.Ensures w (fun G => passes (e.canonical G) (d+1))) : False := by
  unfold passes at hE
  push Not at hE
  obtain ⟨t,ht,p,q,hp,_,hE⟩ := hE
  have hg : ∀ V, ¬ E V → ∃ K ∈ w.Eligible a, ∀ G, Fits w.stem K G → True → ¬ e.canonical G V := by
    simpa using hr
  obtain ⟨M,hm,hbad⟩ := missed_mix hg ht hp hE
  obtain ⟨u,hu,hcomp⟩ := Stem.refine_mix ha M hm
  obtain ⟨b,hb,hb'⟩ := denominator ha
  let goal := fun (N : ℕ) (G : RealCode) =>
    ∀ m ≥ N, test (e.canonical G) ∅ (2*t) 1 b m (d+1)
  have defn (N : ℕ) : Definable (goal N) := by
    apply Definable.all
    intro m
    exact Definable.imp (.const _) (definable_test e.canonical_definable _ _ _ _ _ _)
  have hex : Stem.frame.Ensures u (fun G => ∃ N, goal N G) :=
    (hf.mono hu).imp fun G hG => hG (2*t) (by omega) 1 b (by decide) hb
  obtain ⟨v,hv,m,htest⟩ := hex.cutoff defn
  obtain ⟨k,hk⟩ := hcomp v hv
  obtain ⟨s,hs⟩ := coarse_failure (L := fun _ => True) (e := e) (w := w) (r := v) (q := q) (k := k)
    m ht hp ha hb'
  simp only [blockedOn_true] at hs
  have hpos : 0 < mass a v t m := by
    unfold mass
    exact mul_pos (by positivity) v.positive
  apply no_failure hpos (htest.imp (fun G h => h m le_rfl))
  refine ⟨s,fun N => ?_⟩
  obtain ⟨n,hn,hfail⟩ := hbad _ k hk (max N m)
  exact ⟨n,(le_max_left _ _).trans hn,hfail.mono (hs n ((le_max_right _ _).trans hn))⟩

end Positive_Trees.Packet
