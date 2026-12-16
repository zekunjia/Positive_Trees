module

public import Positive_Trees.DecoderCylinder

@[expose] public section

namespace Positive_Trees.BoundedUse

open Translations

private def insert (k : ℕ) (x : Fin k → Bool) : RealCode :=
  fun i => if hi : i < k then x ⟨i,hi⟩ else false

private theorem bound (s : Word) (q : Decoder) (f : RealCode → RealCode)
    (hr : ∀ y i, prepend s y i ∈ q.2.val (2*i+1, seg (f y) (q.1.val (2*i+1)))) (k : ℕ) :
    ∃ i, k ≤ i ∧ i < totalUse q.1.val (2*(s.length+k+1)) ∧
      ∃ y, f y i ≠ f (fun _ => false) i := by
  by_contra! h
  let F (x : Fin (k+1) → Bool) (i : Fin k) := f (insert _ x) i
  have hinj : Function.Injective F := by
    intro x y eq
    funext j
    let n := s.length + j.val
    have lt : 2*n+1 < 2*(s.length+k+1) := by unfold n; omega
    have he : seg (f (insert _ x)) (q.1.val (2*n+1)) =
        seg (f (insert _ y)) (q.1.val (2*n+1)) := by
      refine seg_ext fun i hi => ?_
      by_cases l : i < k
      · exact congrFun eq ⟨i,l⟩
      · have e := h i (by omega) (hi.trans_le (use_le _ lt))
        exact (e _).trans (e _).symm
    have hx := hr (insert _ x) n
    rw [he] at hx
    have a := Part.mem_unique hx (hr (insert _ y) n)
    simpa [prepend, n, insert, j.isLt] using a
  have bad := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at bad
  have : 0 < 2 ^ k := Nat.two_pow_pos _
  rw [pow_succ] at bad
  omega

private theorem at_rank (W : RealCode) (i n : ℕ)
    (h : n < ((seg W i).filter id).length) :
    ∃ j < i, W j = true ∧ ((seg W j).filter id).length = n := by
  induction i with
  | zero => simp [seg] at h
  | succ i ih =>
    have he : seg W (i+1) = seg W i ++ [W i] := by
      unfold seg
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    by_cases lt : n < ((seg W i).filter id).length
    · obtain ⟨j,hj,hb,hr⟩ := ih lt
      exact ⟨j,by omega,hb,hr⟩
    · refine ⟨i, by omega, ?_⟩
      cases e : W i <;> simp [he, e] at h ⊢ <;> omega

private theorem count_lt {W : RealCode} {i j k : ℕ}
    (hi : i ≤ j) (hj : j < k) (hw : W j = true) :
    ((seg W i).filter id).length < ((seg W k).filter id).length := by
  have mono {a b : ℕ} (h : a ≤ b) :
      ((seg W a).filter id).length ≤ ((seg W b).filter id).length := by
    obtain ⟨w, he⟩ := seg_mono W h
    rw [← he, List.filter_append, List.length_append]
    omega
  have he : seg W (j+1) = seg W j ++ [W j] := by
    unfold seg
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  refine (mono hi).trans_lt (lt_of_lt_of_le ?_ (mono hj))
  simp [he,hw]

theorem variable_bound (s : Word) (q : Decoder) (f : RealCode → RealCode)
    (hr : ∀ y i, prepend s y i ∈ q.2.val (2*i+1, seg (f y) (q.1.val (2*i+1))))
    {W : RealCode} (hw : ∀ i, (∃ y, f y i ≠ f (fun _ => false) i) → W i = true) :
    ∃ b : ℕ → ℕ, Computable b ∧
      ∀ n, ∃ i < b n, W i = true ∧ ((seg W i).filter id).length = n := by
  let step (k : ℕ) := totalUse q.1.val (2*(s.length+k+1))
  have hs : Computable step :=
    (totalUse_computable q.1.property).comp
      (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp
        (Primrec.nat_add.comp (.const s.length) .id))).to_comp
  let u (n : ℕ) : ℕ := Nat.rec 0 (fun _ z => step z) n
  have hu : Computable u :=
    Computable.nat_rec .id (.const 0) (hs.comp (Computable.snd.comp .snd)).to₂
  have count (n : ℕ) : n ≤ ((seg W (u n)).filter id).length := by
    induction n with
    | zero => omega
    | succ n ih =>
      obtain ⟨i,hi,hb,hv⟩ := bound s q f hr (u n)
      exact Nat.succ_le_of_lt (ih.trans_lt (count_lt hi hb (hw i hv)))
  exact ⟨_, hu.comp Computable.succ, fun n => at_rank W _ n (count (n+1))⟩

end Positive_Trees.BoundedUse
