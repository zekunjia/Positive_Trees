module

public import Positive_Trees.Basic
public import Positive_Trees.FlowDefs
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open List

namespace Positive_Trees.Padding

open Flow

variable {T : List Bool → Prop}

def project (σ : List Bool) : List Bool :=
  List.ofFn fun i : Fin ((σ.length + 2) / 4) =>
    σ[4 * i.val + 1]'(by omega)

def pad (T : List Bool → Prop) (σ : List Bool) : Prop :=
  T (project σ) ∧ ∀ i : ℕ, ∀ hi : i < σ.length, i % 4 = 3 → σ[i] = false

instance padDecidable [DecidablePred T] : DecidablePred (pad T) := by
  intro σ
  unfold pad
  infer_instance

theorem project_prefix {σ τ : List Bool} (p : σ <+: τ) :
    project σ <+: project τ := by
  have := p.length_le
  refine List.prefix_iff_getElem.mpr ⟨by simp only [project, List.length_ofFn]; omega, ?_⟩
  intro i hi
  simp only [project, List.getElem_ofFn]
  exact p.getElem _

theorem pad_closed (closed : Closed T) : Closed (pad T) := by
  intro σ τ p ht
  refine ⟨closed (project_prefix p) ht.1, ?_⟩
  intro i hi hz
  exact (p.getElem hi).trans (ht.2 i _ hz)

def projectPath (X : ℕ → Bool) (i : ℕ) : Bool := X (4 * i + 1)

theorem projectPath_mem {X : ℕ → Bool}
    (h : ∀ n : ℕ, pad T (List.ofFn fun i : Fin n => X i)) (m : ℕ) :
    T (List.ofFn fun i : Fin m => projectPath X i) := by
  have eq : project (List.ofFn fun i : Fin (4 * m) => X i) =
      List.ofFn (fun i : Fin m => projectPath X i) := by
    apply List.ext_getElem
    · simp only [project, List.length_ofFn]; omega
    · intro i _ _
      simp only [project, projectPath, List.getElem_ofFn]
  exact eq ▸ (h (4 * m)).1

private def fill {N D : ℕ} (h : N ≤ D) (ρ : List Bool) (u : Fin D → Bool) : List Bool :=
  List.ofFn fun i : Fin N =>
    if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩
    else if i.val % 4 = 1 then (ρ[i.val / 4]?).getD false else false

private theorem fill_mem {N D : ℕ} (h : N ≤ D) {ρ : List Bool}
    (hr : T ρ) (hl : ρ.length = (N + 2) / 4) (u : Fin D → Bool) :
    pad T (fill h ρ u) := by
  constructor
  · have eq : project (fill h ρ u) = ρ := by
      apply List.ext_getElem
      · simp only [project, fill, List.length_ofFn, hl]
      · intro i _ hi
        simp only [project, fill, List.getElem_ofFn,
          ite_eq_right (show ¬ (4 * i + 1) % 2 = 0 by omega),
          ite_eq_left (show (4 * i + 1) % 4 = 1 by omega),
          show (4 * i + 1) / 4 = i by omega, List.getElem?_eq_getElem hi, Option.getD_some]
    exact eq.symm ▸ hr
  · intro i _ hi
    simp only [fill, List.getElem_ofFn, ite_eq_right (show ¬ i % 2 = 0 by omega),
      ite_eq_right (show ¬ i % 4 = 1 by omega)]

theorem pad_infinite (inf : ∀ n : ℕ, ∃ ρ : List Bool, T ρ ∧ ρ.length = n)
    (N : ℕ) : ∃ σ : List Bool, pad T σ ∧ σ.length = N := by
  obtain ⟨ρ, hr, hl⟩ := inf ((N + 2) / 4)
  exact ⟨_, fill_mem (Nat.le_refl N) hr hl (fun _ => false), List.length_ofFn⟩

private def reattach (D : ℕ) (σ : List Bool)
    (v : Fin (D - exponent 1 2 σ.length) → Bool) (i : Fin D) : Bool :=
  if hi : 2 * i.val < σ.length then σ[2 * i.val]
  else v ⟨i.val - exponent 1 2 σ.length, by unfold exponent; omega⟩

private def samples (D : ℕ) (σ : List Bool) : Finset (Fin D → Bool) :=
  Finset.univ.image (reattach D σ)

private theorem card_samples (D : ℕ) (σ : List Bool) :
    (samples D σ).card ≤ weight 1 2 D σ := by
  unfold samples
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool, weight]
  exact Nat.le_refl _

private theorem mem_samples {N D : ℕ} {h : N ≤ D} {ρ σ : List Bool}
    {u : Fin D → Bool} (p : σ <+: fill h ρ u) : u ∈ samples D σ := by
  refine Finset.mem_image.mpr ⟨fun j => u ⟨j.val + exponent 1 2 σ.length, by omega⟩,
    Finset.mem_univ _, ?_⟩
  funext i
  unfold reattach
  split
  next hi =>
    rw [p.getElem hi]
    simp only [fill, List.getElem_ofFn, ite_eq_left (show 2 * i.val % 2 = 0 by omega)]
    congr 1
    exact Fin.ext (by simp)
  · apply congrArg u
    apply Fin.ext
    simp only [exponent]
    omega

private def covered (D : ℕ) : List (List Bool) → Finset (Fin D → Bool)
  | [] => ∅
  | σ :: C => samples D σ ∪ covered D C

private theorem mem_covered {D : ℕ} {u : Fin D → Bool} {σ : List Bool}
    {C : List (List Bool)} (hσ : σ ∈ C) (hu : u ∈ samples D σ) :
    u ∈ covered D C := by
  induction C with
  | nil => simp at hσ
  | cons τ C ih =>
    rw [covered, Finset.mem_union]
    rcases List.mem_cons.mp hσ with rfl | hs
    · exact Or.inl hu
    · exact Or.inr (ih hs)

private theorem card_covered (D : ℕ) (C : List (List Bool)) :
    (covered D C).card ≤ (C.map (weight 1 2 D)).sum := by
  induction C with
  | nil => simp [covered]
  | cons σ C ih =>
    rw [covered, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_samples D σ) ih)

theorem covering_cost {N D : ℕ} (h : N ≤ D) {C : List (List Bool)}
    (inf : ∀ n : ℕ, ∃ ρ : List Bool, T ρ ∧ ρ.length = n)
    (cover : ∀ τ : List Bool, pad T τ → τ.length = N → ∃ σ ∈ C, σ <+: τ) :
    2 ^ D ≤ (C.map (weight 1 2 D)).sum := by
  obtain ⟨ρ, hr, hl⟩ := inf ((N + 2) / 4)
  have full : Finset.univ ⊆ covered D C := by
    intro u _
    obtain ⟨σ, hs, hp⟩ := cover _ (fill_mem h hr hl u) List.length_ofFn
    exact mem_covered hs (mem_samples hp)
  have hc := (Finset.card_le_card full).trans (card_covered D C)
  simpa only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool] using hc

theorem pad_bound (inf : ∀ n : ℕ, ∃ ρ : List Bool, T ρ ∧ ρ.length = n)
    (k : ℕ) : Bound (pad T) 1 2 k := by
  intro N C hc
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ k)).trans
    (covering_cost (show N ≤ grid k N by unfold grid; omega) inf hc.2.2)

private def inflate (h : ℕ) (v : Fin (3 * h) → Bool) : List Bool :=
  List.ofFn fun i : Fin (4 * h) =>
    if hz : i.val % 4 = 3 then false else v ⟨i.val - i.val / 4, by omega⟩

private theorem inflate_surj {h : ℕ} {σ : List Bool} (hs : pad T σ)
    (hl : σ.length = 4 * h) : ∃ v, inflate h v = σ := by
  refine ⟨fun j => σ[j.val + j.val / 3]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp only [inflate, List.length_ofFn, hl]
  · intro i _ hi
    simp only [inflate, List.getElem_ofFn]
    split
    next hz => exact (hs.2 i hi hz).symm
    · congr 1
      omega

theorem pad_card (h : ℕ) (S : Finset (List Bool))
    (hs : ∀ σ ∈ S, pad T σ ∧ σ.length = 4 * h) : S.card ≤ 2 ^ (3 * h) := by
  have sub : S ⊆ Finset.univ.image (inflate h) := by
    intro σ hm
    obtain ⟨v, hv⟩ := inflate_surj (hs σ hm).1 (hs σ hm).2
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool] using hc

theorem pad_null (T : List Bool → Prop) (h : ℕ) :
    ∃ n ≥ h, ∀ S : Finset (List Bool),
      (∀ σ ∈ S, pad T σ ∧ σ.length = n) → S.card ≤ 2 ^ (n - h) := by
  refine ⟨4 * h, by omega, ?_⟩
  rw [show 4 * h - h = 3 * h by omega]
  exact pad_card h

theorem reversal (Trees : Tree → Prop) (Reals : RealCode → Prop)
    (prepare : ∀ S, Trees S → Trees (pad S))
    (decode : ∀ X, Reals X → Reals (projectPath X))
    (solve : ∀ U, Trees U → Closed U → Bound U 1 2 1 →
      ∃ X, Reals X ∧ Path U X)
    (S : Tree) (available : Trees S) (closed : Closed S) (inf : InfiniteTree S) :
    ∃ Y, Reals Y ∧ Path S Y := by
  obtain ⟨X, hx, hp⟩ := solve (pad S) (prepare S available)
    (pad_closed closed) (pad_bound inf 1)
  exact ⟨projectPath X, decode X hx, projectPath_mem hp⟩

end Positive_Trees.Padding
