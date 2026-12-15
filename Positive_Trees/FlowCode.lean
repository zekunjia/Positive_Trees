module

public import Positive_Trees.Basic
public import Positive_Trees.Flow

@[expose] public section

open List

namespace Positive_Trees.Flow

variable {T : Tree} {a b k n : ℕ} {σ : Word} {p q : RealCode}

def bitPos (σ : Word) (i : ℕ) := Nat.pair (Encodable.encode σ) i

def endpoint (k : ℕ) (σ : Word) :=
  max σ.length (bitPos σ (grid k σ.length + 1))

def fits (p : RealCode) (k : ℕ) (σ : Word) (z : ℕ) : Prop :=
  ∀ i : Fin (grid k σ.length + 1), z.testBit i = p (bitPos σ i)

instance (p : RealCode) (k : ℕ) (σ : Word) : DecidablePred (fits p k σ) :=
  fun z => by unfold fits; infer_instance

def coefficient (p : RealCode) (a b k : ℕ) (σ : Word) : ℕ :=
  Nat.findGreatest (fits p k σ) (cap a b k σ)

def decodeTree (p : RealCode) (a b k : ℕ) : Tree := support (coefficient p a b k)

private theorem coeff_congr (he : endpoint k σ ≤ n)
    (h : ∀ i < n, p i = q i) :
    coefficient p a b k σ = coefficient q a b k σ := by
  have heq (z : ℕ) : fits p k σ z ↔ fits q k σ z := by
    unfold fits
    apply forall_congr'
    intro i
    have hi : bitPos σ i < bitPos σ (grid k σ.length + 1) := Nat.pair_lt_pair_right _ i.isLt
    unfold endpoint at he
    rw [h _ (by omega : bitPos σ i < n)]
  unfold coefficient
  apply Nat.findGreatest_eq_iff.mpr
  simp only [heq]
  exact Nat.findGreatest_eq_iff.mp rfl

private def encode (m : Word → ℕ) (i : ℕ) : Bool :=
  match (Encodable.decode (Nat.unpair i).1 : Option Word) with
  | some σ => (m σ).testBit (Nat.unpair i).2
  | none => false

private theorem coeff_encode {m : Word → ℕ} (hm : m σ ≤ cap a b k σ) :
    coefficient (encode m) a b k σ = m σ := by
  have good : fits (encode m) k σ (m σ) := by
    intro i
    simp [encode, bitPos]
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨hm, fun _ => good, ?_⟩
  intro z hz hcap hfit
  apply Nat.ne_of_gt hz
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < grid k σ.length + 1
  · exact (hfit ⟨i, hi⟩).trans (good ⟨i, hi⟩).symm
  have hlt : cap a b k σ < 2 ^ i := Nat.pow_lt_pow_right (by decide)
    (show grid k σ.length - exponent a b σ.length < i by omega)
  rw [Nat.testBit_lt_two_pow (show z < 2 ^ i by omega),
      Nat.testBit_lt_two_pow (show m σ < 2 ^ i by omega)]

structure Tests (T : Tree) (k n : ℕ) (m : Word → ℕ) : Prop where
  root : endpoint k [] ≤ n → m [] = 8
  zero : ∀ σ, endpoint k σ ≤ n → ¬ T σ → m σ = 0
  law : ∀ σ, endpoint k σ ≤ n → endpoint k (σ ++ [false]) ≤ n →
    endpoint k (σ ++ [true]) ≤ n →
    m (σ ++ [false]) + m (σ ++ [true]) = 4 * m σ

private theorem Tests.restrict {d : ℕ} {m m' : Word → ℕ} (h : Tests T k n m)
    (hd : d ≤ n) (he : ∀ σ, endpoint k σ ≤ d → m' σ = m σ) : Tests T k d m' := by
  constructor
  · intro hr
    rw [he _ hr]
    exact h.root (by omega)
  · intro σ hσ ht
    rw [he _ hσ]
    exact h.zero _ (by omega) ht
  · intro σ hσ hl hr
    rw [he _ hl, he _ hr, he _ hσ]
    exact h.law σ (by omega) (by omega) (by omega)

def readBits (s : Word) (i : ℕ) : Bool := s[i]?.getD false

def codeTree (T : Tree) (a b k : ℕ) : Tree :=
  fun s => Tests T k s.length (coefficient (readBits s) a b k)

theorem codeTree_closed (T : Tree) (a b k : ℕ) : Closed (codeTree T a b k) := by
  intro s t h ht
  apply Tests.restrict ht h.length_le
  intro σ he
  apply coeff_congr he
  intro i hi
  have ht' : i < t.length := Nat.lt_of_lt_of_le hi h.length_le
  simp only [readBits, getElem?_eq_getElem hi, getElem?_eq_getElem ht', h.getElem hi]

private theorem seg_read (p : RealCode) (n : ℕ) :
    ∀ i < n, readBits (seg p n) i = p i := by
  intro i hi
  have hs : i < (seg p n).length := by simpa using hi
  rw [readBits, getElem?_eq_getElem hs]
  simp [seg]

private theorem codeTree_seg :
    codeTree T a b k (seg p n) ↔ Tests T k n (coefficient p a b k) := by
  unfold codeTree
  rw [seg_length]
  constructor
  · exact fun h => h.restrict (Nat.le_refl _) fun _ he =>
      (coeff_congr he (seg_read p n)).symm
  · exact fun h => h.restrict (Nat.le_refl _) fun _ he =>
      coeff_congr he (seg_read p n)

theorem codeTree_infinite (ht : Closed T)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : Bound T a b k) :
    InfiniteTree (codeTree T a b k) := by
  intro n
  obtain ⟨m, hr, hm, hl⟩ := finite_flow (T := T) (fun h => ht h) ha hab hb n
  refine ⟨seg (encode m) n, codeTree_seg.mpr ?_, seg_length _ _⟩
  have len (σ : Word) (he : endpoint k σ ≤ n) : σ.length ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) he
  have tests : Tests T k n m := by
    refine ⟨fun _ => hr, fun σ he => (hm σ (len _ he)).1, ?_⟩
    intro σ _ he _
    have := len _ he
    simp only [length_append, length_singleton] at this
    exact hl σ this
  exact tests.restrict (Nat.le_refl _) fun σ he => coeff_encode (hm σ (len σ he)).2

theorem path_flow (hp : Path (codeTree T a b k) p) :
    IsFlow T a b k (coefficient p a b k) := by
  have tests (d : ℕ) := codeTree_seg.mp (hp d)
  constructor
  · exact (tests (endpoint k [])).root (Nat.le_refl _)
  · intro σ
    exact (tests (endpoint k σ)).zero σ (Nat.le_refl _)
  · intro σ
    exact Nat.findGreatest_le _
  · intro σ
    let d := max (endpoint k σ) (max (endpoint k (σ ++ [false])) (endpoint k (σ ++ [true])))
    exact (tests d).law σ (by unfold d; omega) (by unfold d; omega) (by unfold d; omega)

theorem decodeTree_spec (ha : 1 ≤ a) (hab : a ≤ b) (hp : Path (codeTree T a b k) p) :
    PerfectInside T (decodeTree p a b k) ∧ Bound (decodeTree p a b k) a b (k+1) := by
  have hm := path_flow hp
  refine ⟨⟨?_, by simp [decodeTree, support, hm.root], fun _ _ h => hm.closed h,
    hm.splits ha hab⟩, hm.support_bound ha hab⟩
  intro σ hs
  exact Classical.byContradiction fun h => Nat.ne_of_gt hs (hm.zero σ h)

def finiteTests (T : Tree) (k n : ℕ) (m : Word → ℕ) : Prop :=
  (endpoint k [] ≤ n → m [] = 8) ∧
  ∀ d : Fin (n + 1), ∀ v : Fin d.val → Bool,
    let σ := List.ofFn v
    endpoint k σ ≤ n → (¬ T σ → m σ = 0) ∧
      (endpoint k (σ ++ [false]) ≤ n → endpoint k (σ ++ [true]) ≤ n →
        m (σ ++ [false]) + m (σ ++ [true]) = 4 * m σ)

theorem finiteTests_iff {m : Word → ℕ} : finiteTests T k n m ↔ Tests T k n m := by
  constructor
  · intro h
    have check (σ : Word) (he : endpoint k σ ≤ n) :
        (¬ T σ → m σ = 0) ∧
        (endpoint k (σ ++ [false]) ≤ n → endpoint k (σ ++ [true]) ≤ n →
          m (σ ++ [false]) + m (σ ++ [true]) = 4 * m σ) := by
      have hs : σ.length ≤ n := Nat.le_trans (Nat.le_max_left _ _) he
      have z := h.2 ⟨σ.length, Nat.lt_succ_of_le hs⟩ σ.get
      dsimp only at z
      rw [List.ofFn_get] at z
      exact z he
    exact ⟨h.1, fun σ he => (check σ he).1, fun σ he => (check σ he).2⟩
  · exact fun h => ⟨h.root, fun _ _ he => ⟨h.zero _ he, h.law _ he⟩⟩

instance testsDecidable (T : Tree) [DecidablePred T] (k n : ℕ) (m : Word → ℕ) :
    Decidable (Tests T k n m) := by
  letI : Decidable (finiteTests T k n m) := by unfold finiteTests; infer_instance
  exact decidable_of_iff _ finiteTests_iff

instance codeTreeDecidable (T : Tree) [DecidablePred T] (a b k : ℕ) :
    DecidablePred (codeTree T a b k) := fun _ => testsDecidable T _ _ _

instance decodeTreeDecidable (p : RealCode) (a b k : ℕ) :
    DecidablePred (decodeTree p a b k) := fun σ => inferInstanceAs
      (Decidable (0 < coefficient p a b k σ))

end Positive_Trees.Flow
