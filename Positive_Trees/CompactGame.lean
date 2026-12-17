module

public import Positive_Trees.CompactAdvice

@[expose] public section

namespace Positive_Trees.CompactGame

open Fair MeasureTheory Relation

abbrev Query := ℕ × ℕ
abbrev Eval := Query → RealCode → Part ℕ

structure Round where
  query : Query
  advice : Set RealCode
  reply : ℕ

/-- Histories are newest first. Arthur sees replies only and asks (left) or stops (right).
Nimue sees the forbidden label, all previous moves and the current query. -/
abbrev Arthur := List ℕ → Part (Query ⊕ ℕ)
abbrev Nimue (k : ℕ) := Fin k → List Round → Query → Part (Set RealCode)

def Legal (k : ℕ) (E : Eval) (q : Query) (K : Set RealCode) : Prop :=
  IsCompact K ∧ 1 - 1 / (k : ℝ) ≤ μ.real K ∧ ∀ x ∈ K, (E q x).Dom

def Reply (E : Eval) (q : Query) (K : Set RealCode) (b : ℕ) : Prop :=
  ∃ x ∈ K, b ∈ E q x

variable {k : ℕ}

def Ask (E : Eval) (a : Arthur) (u : Nimue k) (i : Fin k)
    (h : List Round) (q : Query) (K : Set RealCode) : Prop :=
  Sum.inl q ∈ a (h.map Round.reply) ∧ K ∈ u i h q ∧ Legal k E q K

def Step (E : Eval) (a : Arthur) (u : Nimue k) (i : Fin k)
    (h h' : List Round) : Prop :=
  ∃ q K b, Ask E a u i h q K ∧ Reply E q K b ∧ h' = ⟨q, K, b⟩ :: h

/-- At every reachable position ask legally or stop with a permitted label.
Every play in which Merlin replies legally must terminate. -/
structure Wins (E : Eval) (a : Arthur) (u : Nimue k) : Prop where
  safe : ∀ i h, ReflTransGen (Step E a u i) [] h →
    (∃ q K, Ask E a u i h q K) ∨
    (∃ b, Sum.inr b ∈ a (h.map Round.reply) ∧ b < k ∧ b ≠ i.val)
  terminates : ∀ i (p : ℕ → List Round), p 0 = [] → (∀ n, Step E a u i (p n) (p (n+1))) → False

/-- LT reduction from Error at 1/k to ProbError at 1/k with compact advice.
E (e,n) x interprets the oracle program e on input n with oracle x. -/
def ErrorLTProbError (k : ℕ) (E : Eval) : Prop :=
  ∃ a : Arthur, Partrec a ∧ ∃ u : Nimue k, Wins E a u

variable {E : Eval} {a : Arthur} {u : Nimue k}

private structure Together (E : Eval) (a : Arthur) (u : Nimue k) where
  history : Fin k → List Round
  reached : ∀ i, ReflTransGen (Step E a u i) [] (history i)
  same : ∀ i j, (history i).map Round.reply = (history j).map Round.reply

private theorem must_ask (win : Wins E a u) (s : Together E a u) (i : Fin k) :
    ∃ q K, Ask E a u i (s.history i) q K := by
  rcases win.safe i _ (s.reached i) with ask | ⟨b, hb, hlt, _⟩
  · exact ask
  let j : Fin k := ⟨b, hlt⟩
  rw [s.same i j] at hb
  rcases win.safe j _ (s.reached j) with ⟨q, K, ask⟩ | ⟨v, hv, _, ne⟩
  · have bad := Part.mem_unique hb ask.1
    cases bad
  · exact (ne (Sum.inr.inj (Part.mem_unique hv hb))).elim

private theorem advance (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r)
    (win : Wins E a u) (s : Together E a u) :
    ∃ t : Together E a u, ∀ i, Step E a u i (s.history i) (t.history i) := by
  let j : Fin k := ⟨0, by omega⟩
  obtain ⟨q, _, hq⟩ := must_ask win s j
  have all (i : Fin k) : ∃ K, Ask E a u i (s.history i) q K := by
    obtain ⟨v, K, hv⟩ := must_ask win s i
    have hi := hv.1
    rw [s.same i j] at hi
    have eq : v = q := Sum.inl.inj (Part.mem_unique hi hq.1)
    exact ⟨K, eq ▸ hv⟩
  choose K hK using all
  have legal (i) := (hK i).2.2
  obtain ⟨x, hx⟩ := compact_advice_intersection hk hnd K
    (fun i => (legal i).1) (fun i => (legal i).2.1)
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp ((legal j).2.2 x (hx j))
  let next (i : Fin k) : List Round := ⟨q, K i, b⟩ :: s.history i
  have step (i) : Step E a u i (s.history i) (next i) :=
    ⟨q, K i, b, hK i, ⟨x, hx i, hb⟩, rfl⟩
  refine ⟨⟨next, fun i => (s.reached i).tail (step i), ?_⟩, step⟩
  intro i l
  simp only [next, List.map_cons, s.same i l]

/-- No winning pair exists for a non-power-of-two denominator, even without
a computability restriction on Arthur or on the interpretation of the queries. -/
theorem no_winning_pair (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r)
    (E : Eval) (a : Arthur) (u : Nimue k) : ¬ Wins E a u := by
  intro win
  let start : Together E a u := ⟨fun _ => [], fun _ => .refl, fun _ _ => rfl⟩
  choose next step using advance hk hnd win
  let i : Fin k := ⟨0, by omega⟩
  apply win.terminates i (fun n => (next^[n] start).history i) rfl
  intro n
  rw [Function.iterate_succ_apply']
  exact step _ i

/-- Error at 1/k does not LT-reduce to ProbError at 1/k with compact advice
when k ≥ 2 is not a power of two. -/
theorem error_not_le_probError (hk : 2 ≤ k) (hnd : ¬ ∃ r : ℕ, k = 2^r)
    (E : Eval) : ¬ ErrorLTProbError k E := by
  rintro ⟨a, _, u, win⟩
  exact no_winning_pair hk hnd E a u win

/-- The compact-advice reduction fails at error probability 1/3. -/
theorem error_third_not_le_probError (E : Eval) : ¬ ErrorLTProbError 3 E := by
  apply error_not_le_probError (by decide)
  rintro ⟨n, h⟩
  have hd : 3 ∣ 2^n := h ▸ dvd_refl _
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

end Positive_Trees.CompactGame
