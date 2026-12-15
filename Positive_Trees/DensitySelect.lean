module

public import Positive_Trees.DensityDecode
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Positive_Trees.Density

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_complete (x : Word) : x ∈ words x.length := by
  induction x with
  | nil => simp [words]
  | cons b x ih => cases b <;> simp [words, ih]

def slot (n j : Nat) : Word := (words n)[j]?.getD []

def failures (T : Test) (z m : Nat) : Bool :=
  let (i, p) := Nat.unpair z
  let (n, j) := Nat.unpair p
  let q := 2^(i+3)
  decide (q * count T (slot n j) m + 2^m < q * 2^m)

def accepts (D : Nat → Bool) (i n j : Nat) : Bool :=
  !D (Nat.pair i (Nat.pair n j))

theorem accepts_iff {T : Test} {D : Nat → Bool} (hd : Decides (failures T) D)
    (i n j : Nat) : accepts D i n j = true ↔ Accurate T i (slot n j) := by
  unfold Decides at hd
  simp only [accepts, Bool.not_eq_true', ← Bool.not_eq_true, hd, failures, Nat.unpair_pair,
    decide_eq_true_eq, not_exists, Nat.not_lt, Accurate, Good, Nat.one_mul]

def acceptsLevel (D : Nat → Bool) (i n : Nat) : Bool :=
  (List.range (words n).length).any (accepts D i n)

theorem exists_level {T : Test} (ht : IsTree T) (hp : Positive T) {D : Nat → Bool}
    (hd : Decides (failures T) D) (i : Nat) : ∃ n, acceptsLevel D i n = true := by
  have hpow : 1 < 2^(i+3) := by simp
  obtain ⟨x, hx⟩ := individual ht hp (by decide : 0 < 1) hpow
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (words_complete x)
  refine ⟨x.length, List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
  rw [accepts_iff hd, slot, List.getElem?_eq_getElem hj, he]
  exact hx

def pick (D : Nat → Bool) (i n : Nat) : Word :=
  slot n (((List.range (words n).length).find? (accepts D i n)).getD 0)

theorem pick_correct {T : Test} {D : Nat → Bool} (hd : Decides (failures T) D)
    (i n : Nat) (h : acceptsLevel D i n = true) : Accurate T i (pick D i n) := by
  unfold pick
  cases hf : (List.range (words n).length).find? (accepts D i n) with
  | none =>
    obtain ⟨j, hj, hh⟩ := List.any_eq_true.mp h
    exact False.elim (List.find?_eq_none.mp hf j hj hh)
  | some j => exact (accepts_iff hd i n j).mp (List.find?_some hf)

def select (D : Nat → Bool) (h : ∀ i, ∃ n, acceptsLevel D i n = true) (i : Nat) : Word :=
  pick D i (Nat.find (h i))

theorem select_correct {T : Test} (ht : IsTree T) (hp : Positive T) {D : Nat → Bool}
    (hd : Decides (failures T) D) :
    Choices T (select D (exists_level ht hp hd)) :=
  fun i => pick_correct hd i _ (Nat.find_spec (exists_level ht hp hd i))

end Positive_Trees.Density
