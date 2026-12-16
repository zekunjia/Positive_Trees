module

public import Positive_Trees.DegreeDefs
public import Positive_Trees.EndpointPA

public section

namespace Positive_Trees

open Fair Packet.Program Encodable List MeasureTheory

private theorem level_width_computable {c : ℕ → RealCode} (hc : Computable₂ c) :
    Computable₂ (fun i n => width (unpack (c i)) n) := by
  classical
  let L (a : ℕ × ℕ) := Density.words a.2
  let step (a : ℕ × ℕ) (q : ℕ × ℕ) :=
    q.2 + (c a.1 (encode ((L a).getD q.1 []))).toNat
  have hl : Computable L := words_prim.to_comp.comp .snd
  have hs : Computable₂ step :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp .snd)
      ((Primrec.dom_bool Bool.toNat).to_comp.comp (hc.comp (Computable.fst.comp .fst)
        (Computable.encode.comp ((Primrec.list_getD []).to_comp.comp
          (hl.comp .fst) (Computable.fst.comp .snd)))))).to₂
  apply (Computable.nat_rec (Computable.list_length.comp hl) (.const 0) hs).of_eq
  intro a
  have aux (n : ℕ) (hn : n ≤ (L a).length) :
      Nat.rec (motive := fun _ => ℕ) 0 (fun i b => step a (i, b)) n =
        (((L a).take n).filter (unpack (c a.1))).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [take_succ_eq_append_getElem hn, filter_append, length_append]
      change step a (n, _) = _
      rw [ih (Nat.le_of_succ_le hn)]
      simp [step, unpack, getD_eq_getElem?_getD, getElem?_eq_getElem hn]
      cases h : c a.1 (encode ((L a)[n])) <;> simp [h]
  simpa only [take_length, L, width_filter] using aux _ le_rfl

private theorem within_iff {d : ℕ} (hd : 2 ≤ d) {T : Tree} (ht : Closed T) (k : ℕ) :
    μ.real {x | Path T x} < 1 - 1 / (d : ℝ) + 1 / ((k : ℝ) + 1) ↔
      ∃ n, d * (k+1) * width T n < ((d-1) * (k+1) + d) * 2^n := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₁ : 1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / d := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_div, div_self hd₀.ne']
  have level (n : ℕ) :
      (width T n : ℝ) / 2^n < 1 - 1 / (d : ℝ) + 1 / ((k : ℝ) + 1) ↔
        d * (k+1) * width T n < ((d-1) * (k+1) + d) * 2^n := by
    rw [h₁, div_add_div _ _ hd₀.ne' (by positivity), mul_one,
      div_lt_div_iff₀ (pow_pos zero_lt_two _) (by positivity), mul_comm (width T n : ℝ)]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (measure_ge_of_levels ht fun n =>
      le_of_not_gt fun hl => (hn n).not_gt ((level n).mp hl))
  · rintro ⟨n, hn⟩
    have sub : {x | Path T x} ⊆ {x | T (seg x n)} := fun _ hx => hx n
    have h := measureReal_mono (μ := μ) sub
    rw [level_mass] at h
    exact h.trans_lt ((level n).mpr hn)

/-- Equality with the common measure lower bound is a Π⁰₂ condition on row indices. -/
theorem endpoint_rows_pi02 {d : ℕ} (hd : 2 ≤ d) {c : ℕ → RealCode} (hc : Computable₂ c)
    (ht : ∀ j, Closed (unpack (c j)))
    (hm : ∀ j, 1 - 1 / (d : ℝ) ≤ μ.real {x | Path (unpack (c j)) x}) :
    IsPi02 (endpointRows d c) := by
  refine ⟨fun i k n => decide (d * (k+1) * width (unpack (c i)) n <
    ((d-1) * (k+1) + d) * 2^n), ?_, fun i => ?_⟩
  · have hk : Computable (fun p : ℕ × ℕ × ℕ => p.2.1 + 1) :=
      Computable.succ.comp (Computable.fst.comp .snd)
    have hn : Computable (fun p : ℕ × ℕ × ℕ => (2 : ℕ)^p.2.2) := by
      simp_rw [← words_length]
      exact Computable.list_length.comp (words_prim.to_comp.comp (Computable.snd.comp .snd))
    exact Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const d) hk)
        ((level_width_computable hc).comp .fst (Computable.snd.comp .snd)))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (.const (d-1)) hk) (.const d)) hn)
  simp only [endpointRows, decide_eq_true_eq, ← within_iff hd (ht i)]
  constructor
  · intro h k
    rw [h]
    exact lt_add_of_pos_right _ (by positivity)
  · intro h
    apply le_antisymm _ (hm i)
    by_contra! hh
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hh)
    exact (h k).not_ge (by linarith)

end Positive_Trees
