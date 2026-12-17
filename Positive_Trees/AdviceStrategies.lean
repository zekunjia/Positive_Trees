module

public import Positive_Trees.AdviceClassification

@[expose] public section

namespace Positive_Trees.CompactGame

open Relation

variable {k : ℕ}

def FrontAsk (ε : ℝ) (E : Eval) (a : Arthur) (u : Nimue k) (i : Fin k)
    (h : List Round) (q : Query) (K : Set RealCode) : Prop :=
  Sum.inl q ∈ a (h.map Round.reply) ∧ K ∈ u i h q ∧ Admissible ε E q K

def FrontStep (ε : ℝ) (E : Eval) (a : Arthur) (u : Nimue k) (i : Fin k)
    (h h' : List Round) : Prop :=
  ∃ q K b, FrontAsk ε E a u i h q K ∧ Reply E q K b ∧ h' = ⟨q, K, b⟩ :: h

/-- Winning strategies with full private histories at an arbitrary compact-advice bound. -/
structure FrontWins (ε : ℝ) (E : Eval) (a : Arthur) (u : Nimue k) : Prop where
  safe : ∀ i h, ReflTransGen (FrontStep ε E a u i) [] h →
    (∃ q K, FrontAsk ε E a u i h q K) ∨
    (∃ b, Sum.inr b ∈ a (h.map Round.reply) ∧ b < k ∧ b ≠ i.val)
  terminates : ∀ i (p : ℕ → List Round), p 0 = [] →
    (∀ n, FrontStep ε E a u i (p n) (p (n+1))) → False

structure BackRound (k : ℕ) where
  forbidden : Fin k
  reply : Fin k

abbrev BackNimue (k : ℕ) := Query → Set RealCode → List (BackRound k) → Part (Fin k)

def backReplies (h : List (BackRound k)) : List ℕ := h.map fun t => t.reply.val

def BackAsk (a : BackArthur) (u : BackNimue k) (q : Query) (K : Set RealCode)
    (h : List (BackRound k)) (i : Fin k) : Prop :=
  none ∈ a (q, backReplies h) ∧ i ∈ u q K h

def BackStep (a : BackArthur) (u : BackNimue k) (q : Query) (K : Set RealCode)
    (h h' : List (BackRound k)) : Prop :=
  ∃ i j, BackAsk a u q K h i ∧ j ≠ i ∧ h' = ⟨i, j⟩ :: h

/-- In the reverse game Nimue sees the compact set and past exclusions; Arthur does not. -/
structure BackWins (ε : ℝ) (E : Eval) (a : BackArthur) (u : BackNimue k) : Prop where
  safe : ∀ q K, Admissible ε E q K → ∀ h, ReflTransGen (BackStep a u q K) [] h →
    (∃ i, BackAsk a u q K h i) ∨
    (∃ b, some b ∈ a (q, backReplies h) ∧ Reply E q K b)
  terminates : ∀ q K, Admissible ε E q K → ∀ p : ℕ → List (BackRound k),
    p 0 = [] → (∀ n, BackStep a u q K (p n) (p (n+1))) → False

def ExplicitErrorToProb (k : ℕ) (ε : ℝ) (E : Eval) : Prop :=
  ∃ a : Arthur, Partrec a ∧ ∃ u : Nimue k, FrontWins ε E a u

def ExplicitProbToError (ε : ℝ) (k : ℕ) (E : Eval) : Prop :=
  ∃ a : BackArthur, Partrec a ∧ ∃ u : BackNimue k, BackWins ε E a u

section

variable {H : Type} {step : H → H → Prop} {safe : H → Prop} {x : H}

private def Secured (step : H → H → Prop) (safe : H → Prop) (x : H) : Prop :=
  (∀ y, ReflTransGen step x y → safe y) ∧
  ∀ p : ℕ → H, p 0 = x → (∀ n, step (p n) (p (n+1))) → False

private theorem secure (now : safe x) (later : ∀ y, step x y → Secured step safe y) :
    Secured step safe x := by
  constructor
  · intro y hy
    rcases hy.cases_head with rfl | ⟨z, hz, h⟩
    · exact now
    · exact (later z hz).1 y h
  · intro p eq go
    subst x
    exact (later (p 1) (go 0)).2 (fun n => p (n+1)) rfl (fun n => go (n+1))

private theorem from_termination {P : H → Prop}
    (term : ∀ p : ℕ → H, p 0 = x → (∀ n, step (p n) (p (n+1))) → False)
    (ind : ∀ y, ReflTransGen step x y → (∀ z, step y z → P z) → P y) : P x := by
  classical
  by_contra bad
  let B := {y : H // ReflTransGen step x y ∧ ¬ P y}
  have move (y : B) : ∃ z : B, step y.val z.val := by
    by_contra no
    apply y.property.2
    apply ind y.val y.property.1
    intro z hz
    exact Classical.byContradiction fun hn => no ⟨⟨z, y.property.1.tail hz, hn⟩, hz⟩
  choose next go using move
  let start : B := ⟨x, .refl, bad⟩
  apply term (fun n => (next^[n] start).val) rfl
  intro n
  rw [Function.iterate_succ_apply']
  exact go _

end

private inductive Plan (D B : Type) where
  | stop
  | ask (advice : D) (next : B → Plan D B)

namespace Plan

variable {D B : Type}

private def choice : Plan D B → Part D
  | .stop => Part.none
  | .ask d _ => Part.some d

private def advance : Plan D B → B → Plan D B
  | .stop, _ => .stop
  | .ask _ next, b => next b

private def replay (root : Plan D B) : List B → Plan D B
  | [] => root
  | b :: h => advance (replay root h) b

private noncomputable def children (legal : B → Prop) (P : B → Plan D B → Prop)
    (h : ∀ b, legal b → ∃ p, P b p) (b : B) : Plan D B := by
  classical
  exact if hb : legal b then Classical.choose (h b hb) else .stop

private theorem children_spec {legal : B → Prop} {P : B → Plan D B → Prop}
    (h : ∀ b, legal b → ∃ p, P b p) {b : B} (hb : legal b) :
    P b (children legal P h b) := by
  rw [children, dite_eq_left hb]
  exact Classical.choose_spec (h b hb)

end Plan

variable {ε : ℝ} {E : Eval}

section

variable {a : Arthur} {i : Fin k}

private abbrev FrontPlan := Plan (Set RealCode) ℕ

private inductive FrontTrace (ε : ℝ) (E : Eval) (a : Arthur) (i : Fin k) :
    List ℕ → FrontPlan → Prop where
  | done {h b} (stop : Sum.inr b ∈ a h) (lt : b < k) (ne : b ≠ i.val) :
      FrontTrace ε E a i h .stop
  | ask {h q K} {next : ℕ → FrontPlan} (query : Sum.inl q ∈ a h)
      (legal : Admissible ε E q K)
      (go : ∀ b, Reply E q K b → FrontTrace ε E a i (b :: h) (next b)) :
      FrontTrace ε E a i h (.ask K next)

private theorem front_plan {h} (win : FrontWin ε E a i h) :
    ∃ t, FrontTrace ε E a i h t := by
  induction win with
  | done stop lt ne => exact ⟨_, .done stop lt ne⟩
  | ask query legal _ ih => exact ⟨_, .ask query legal (fun _ hb => Plan.children_spec ih hb)⟩

private def frontSafe (ε : ℝ) (E : Eval) (a : Arthur) (u : Nimue k) (i : Fin k)
    (h : List Round) : Prop :=
  (∃ q K, FrontAsk ε E a u i h q K) ∨
  (∃ b, Sum.inr b ∈ a (h.map Round.reply) ∧ b < k ∧ b ≠ i.val)

private theorem front_secure {root : FrontPlan} {u : Nimue k}
    (policy : ∀ h q, u i h q = (root.replay (h.map Round.reply)).choice)
    {l t} (tr : FrontTrace ε E a i l t)
    (h : List Round) (vis : h.map Round.reply = l) (pos : root.replay l = t) :
    Secured (FrontStep ε E a u i) (frontSafe ε E a u i) h := by
  induction tr generalizing h with
  | done stop lt ne =>
    subst_vars
    refine secure ?_ ?_
    · exact Or.inr ⟨_, stop, lt, ne⟩
    rintro _ ⟨_, _, _, ha, _, _⟩
    cases Part.mem_unique stop ha.1
  | @ask l q K next query legal go ih =>
    subst l
    have pick : K ∈ u i h q := by
      rw [policy, pos]
      exact Part.mem_some _
    refine secure ?_ ?_
    · exact Or.inl ⟨q, K, query, pick, legal⟩
    rintro _ ⟨q', K', b, ⟨hq, hK, _⟩, hb, rfl⟩
    cases Sum.inl.inj (Part.mem_unique hq query)
    cases Part.mem_unique hK pick
    exact ih b hb _ rfl (by rw [Plan.replay, pos]; rfl)

/-- The helper may use the full history. The public strategy is unchanged. -/
theorem front_wins_iff (k : ℕ) (ε : ℝ) (E : Eval) (a : Arthur) :
    (∃ u : Nimue k, FrontWins ε E a u) ↔ ∀ i : Fin k, FrontWin ε E a i [] := by
  constructor
  · rintro ⟨u, w⟩ i
    refine from_termination (P := fun h => FrontWin ε E a i (h.map Round.reply))
      (w.terminates i) ?_
    intro h reached ih
    rcases w.safe i h reached with ⟨q, K, ask⟩ | ⟨b, stop, lt, ne⟩
    · exact .ask ask.1 ask.2.2 (fun b hb => ih _ ⟨q, K, b, ask, hb, rfl⟩)
    · exact .done stop lt ne
  · intro all
    choose root tr using fun i => front_plan (all i)
    let u : Nimue k := fun i h _ => ((root i).replay (h.map Round.reply)).choice
    have win (i : Fin k) : Secured (FrontStep ε E a u i) (frontSafe ε E a u i) [] :=
      front_secure (root := root i) (fun _ _ => rfl) (tr i) [] rfl rfl
    exact ⟨u, fun i => (win i).1, fun i => (win i).2⟩

end

section

variable {a : BackArthur} {q : Query} {K : Set RealCode}

private abbrev BackPlan (k : ℕ) := Plan (Fin k) (Fin k)

private inductive BackTrace (k : ℕ) (E : Eval) (a : BackArthur) (q : Query)
    (K : Set RealCode) : List ℕ → BackPlan k → Prop where
  | done {h b} (stop : some b ∈ a (q,h)) (legal : Reply E q K b) :
      BackTrace k E a q K h .stop
  | ask {h} {i : Fin k} {next : Fin k → BackPlan k} (query : none ∈ a (q,h))
      (go : ∀ j : Fin k, j ≠ i → BackTrace k E a q K (j.val :: h) (next j)) :
      BackTrace k E a q K h (.ask i next)

private theorem back_plan {h} (win : BackWin k E a q K h) :
    ∃ t, BackTrace k E a q K h t := by
  induction win with
  | done stop legal => exact ⟨_, .done stop legal⟩
  | ask query i _ ih => exact ⟨_, .ask (i := i) query (fun _ hj => Plan.children_spec ih hj)⟩

private def backSafe (E : Eval) (a : BackArthur) (u : BackNimue k) (q : Query)
    (K : Set RealCode) (h : List (BackRound k)) : Prop :=
  (∃ i, BackAsk a u q K h i) ∨ (∃ b, some b ∈ a (q, backReplies h) ∧ Reply E q K b)

private theorem back_secure {root : BackPlan k} {u : BackNimue k}
    (policy : ∀ h, u q K h = (root.replay (h.map BackRound.reply)).choice)
    {l t} (tr : BackTrace k E a q K l t)
    (h : List (BackRound k)) (vis : backReplies h = l)
    (pos : root.replay (h.map BackRound.reply) = t) :
    Secured (BackStep a u q K) (backSafe E a u q K) h := by
  induction tr generalizing h with
  | done stop legal =>
    subst_vars
    refine secure ?_ ?_
    · exact Or.inr ⟨_, stop, legal⟩
    rintro _ ⟨_, _, ha, _, _⟩
    cases Part.mem_unique stop ha.1
  | @ask l i next query go ih =>
    subst l
    have pick : i ∈ u q K h := by
      rw [policy, pos]
      exact Part.mem_some _
    refine secure ?_ ?_
    · exact Or.inl ⟨i, query, pick⟩
    rintro _ ⟨i', j, ⟨_, hi⟩, hj, rfl⟩
    cases Part.mem_unique hi pick
    exact ih j hj _ rfl (by rw [List.map_cons, Plan.replay, pos]; rfl)

/-- For a fixed public strategy, the reverse game admits one helper strategy
exactly when each legal initial input admits a well-founded play tree. -/
theorem back_wins_iff (k : ℕ) (ε : ℝ) (E : Eval) (a : BackArthur) :
    (∃ u : BackNimue k, BackWins ε E a u) ↔
      ∀ q K, Admissible ε E q K → BackWin k E a q K [] := by
  classical
  constructor
  · rintro ⟨u, w⟩ q K legal
    refine from_termination (P := fun h => BackWin k E a q K (backReplies h))
      (w.terminates q K legal) ?_
    intro h reached ih
    rcases w.safe q K legal h reached with ⟨i, ask⟩ | ⟨b, stop, hb⟩
    · exact .ask ask.1 i (fun j hj => ih _ ⟨i, j, ask, hj, rfl⟩)
    · exact .done stop hb
  · intro all
    have plans (q K) : ∃ t, Admissible ε E q K → BackTrace k E a q K [] t := by
      by_cases legal : Admissible ε E q K
      · obtain ⟨t, ht⟩ := back_plan (all q K legal)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨.stop, fun h => (legal h).elim⟩
    choose root tr using plans
    let u : BackNimue k := fun q K h => ((root q K).replay (h.map BackRound.reply)).choice
    have win (q K) (legal : Admissible ε E q K) :
        Secured (BackStep a u q K) (backSafe E a u q K) [] :=
      back_secure (root := root q K) (fun _ => rfl) (tr q K legal) [] rfl rfl
    exact ⟨u, fun q K h => (win q K h).1, fun q K h => (win q K h).2⟩

end

theorem explicit_error_to_prob_iff (k : ℕ) (ε : ℝ) (E : Eval) :
    ExplicitErrorToProb k ε E ↔ ErrorToProb k ε E := by
  simp only [ExplicitErrorToProb, ErrorToProb, front_wins_iff]

theorem explicit_prob_to_error_iff (ε : ℝ) (k : ℕ) (E : Eval) :
    ExplicitProbToError ε k E ↔ ProbToError ε k E := by
  simp only [ExplicitProbToError, ProbToError, back_wins_iff]

/-- The original reciprocal-bound game is the specialization at error 1/k. -/
theorem wins_iff_front_wins (E : Eval) (a : Arthur) (u : Nimue k) :
    Wins E a u ↔ FrontWins (1 / (k : ℝ)) E a u :=
  ⟨fun w => ⟨w.safe, w.terminates⟩, fun w => ⟨w.safe, w.terminates⟩⟩

theorem errorLTProbError_iff (k : ℕ) (E : Eval) :
    ErrorLTProbError k E ↔ ErrorToProb k (1 / (k : ℝ)) E := by
  rw [← explicit_error_to_prob_iff]
  simp only [ErrorLTProbError, ExplicitErrorToProb, wins_iff_front_wins]

/-- Both thresholds for the games with explicit, full-history helper strategies. -/
theorem explicit_classification {r : ℕ} (he : ε < 1) (hr : LeastFit ε r) (hk : 2 ≤ k) :
    (ExplicitErrorToProb k ε oracleEval ↔ r ≤ k) ∧
    (ExplicitProbToError ε k oracleEval ↔ k ≤ r) := by
  rw [explicit_error_to_prob_iff, explicit_prob_to_error_iff]
  exact classification he hr hk

theorem explicit_third_equiv_four :
    ExplicitErrorToProb 4 (1/3) oracleEval ∧ ExplicitProbToError (1/3) 4 oracleEval := by
  rw [explicit_error_to_prob_iff, explicit_prob_to_error_iff]
  exact third_equiv_four

end Positive_Trees.CompactGame

