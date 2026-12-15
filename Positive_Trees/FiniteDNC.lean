module

public import Positive_Trees.PABinary

@[expose] public section

namespace Positive_Trees

open Denumerable Nat.Partrec.Code
open Nat.Partrec (Code)

namespace FiniteDNC

private def diag (e : ℕ) := eval (ofNat Code e) e

private def joint (n : ℕ) : Part ℕ :=
  (diag n.unpair.1).bind fun a => Part.map (fun b => b + 2 * a) (diag n.unpair.2)

private theorem joint_partrec : Nat.Partrec joint := by
  have hd : Partrec diag := eval_part.comp (.ofNat Code) .id
  have hs : Computable (fun p : (ℕ × ℕ) × ℕ => p.2 + 2 * p.1.2) :=
    (Primrec.nat_add.comp .snd (Primrec.nat_mul.comp (.const 2) (Primrec.snd.comp .fst))).to_comp
  exact Partrec.nat_iff.mp ((hd.comp (Computable.fst.comp .unpair)).bind
    (((hd.comp (Computable.snd.comp (Computable.unpair.comp .fst))).map hs.to₂).to₂))

private def test (z : ℕ) : ℕ :=
  let b := z.unpair.1.unpair.1
  let t := z.unpair.1.unpair.2
  if evaln t (ofNat Code b) b = some z.unpair.2 then 0 else 1

private theorem test_prim : Primrec test := by
  have u := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have b := Primrec.fst.comp u
  exact Primrec.ite (Primrec.eq.comp
    (primrec_evaln.comp (((Primrec.snd.comp u).pair ((Primrec.ofNat Code).comp b)).pair b))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.unpair))) (.const 0) (.const 1)

private theorem find_match {O : Tapes} {g : ℕ → ℕ} (ht : Total O g)
    (h : ∀ a, ∃ b, g (Nat.pair a b) % 2 ∈ diag b) :
    ∃ k, Total O k ∧ ∀ a, g (Nat.pair a (k a)) % 2 ∈ diag (k a) := by
  let i (n : ℕ) := Nat.pair n.unpair.1 n.unpair.2.unpair.1
  have hi : Total O i := Total.left.pair (Total.left.comp Total.right)
  have hr : Total O (fun n => g (i n) % 2) :=
    (Total.prim (Primrec.nat_mod.comp .id (.const 2))).comp (ht.comp hi)
  let p (n : ℕ) := test (Nat.pair n.unpair.2 (g (i n) % 2))
  have hp : Total O p := (Total.prim test_prim).comp (Total.right.pair hr)
  have ex : ∀ a, ∃ w, p (Nat.pair a w) = 0 := by
    intro a
    obtain ⟨b, hb⟩ := h a
    obtain ⟨t, ht'⟩ := evaln_complete.mp hb
    refine ⟨Nat.pair b t, ?_⟩
    simp [p, test, i, show evaln t (ofNat Code b) b = some _ from ht']
  have hit (a w : ℕ) (hw : p (Nat.pair a w) = 0) :
      g (Nat.pair a w.unpair.1) % 2 ∈ diag w.unpair.1 := by
    simp [p, test, i] at hw
    exact evaln_complete.mpr ⟨w.unpair.2, hw⟩
  exact ⟨_, Total.left.comp (hp.least ex), fun a => hit a _ (Nat.find_spec (ex a))⟩

private theorem reduce {O : Tapes} {d : ℕ} (hd : 2 ≤ d) {f : ℕ → ℕ}
    (hf : FiniteDNC (d+1) f) (ht : Total O f) :
    ∃ h, Total O h ∧ FiniteDNC d h := by
  obtain ⟨g, hg, hb, avoid⟩ := hf.avoid ht joint_partrec
  have hmod : Total O (fun n => g n % 2) :=
    (Total.prim (Primrec.nat_mod.comp .id (.const 2))).comp hg
  by_cases h : ∀ a, ∃ b, g (Nat.pair a b) % 2 ∈ diag b
  · obtain ⟨k, hk, hit⟩ := find_match hg h
    have hdiv := (Total.prim (Primrec.nat_div.comp .id (.const 2))).comp hg
    refine ⟨_, hdiv.comp ((Total.prim Primrec.id).pair hk), ?_, ?_⟩
    · intro a
      change g (Nat.pair a (k a)) / 2 < d
      have := hb (Nat.pair a (k a))
      omega
    · intro a ha
      apply avoid (Nat.pair a (k a))
      simp only [joint, Nat.unpair_pair]
      exact Part.mem_bind_iff.mpr ⟨_, ha, (Part.mem_map_iff _).mpr
        ⟨_, hit a, Nat.mod_add_div _ 2⟩⟩
  · push Not at h
    obtain ⟨a, ha⟩ := h
    exact ⟨_, hmod.comp ((Total.const a).pair (.prim Primrec.id)),
      fun _ => lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2)) hd, ha⟩

end FiniteDNC

/-- For each finite range of size at least two, an oracle has PA degree
exactly when it computes a diagonally noncomputable function in that range. -/
theorem pa_iff_finite_dnc (O : Tapes) {d : ℕ} (hd : 2 ≤ d) :
    PADegree O ↔ ∃ f, Total O f ∧ FiniteDNC d f := by
  constructor
  · intro h
    obtain ⟨f, ht, hf⟩ := (pa_iff_binary_dnc O).mp h
    exact ⟨f, ht, fun i => (hf.1 i).trans_le hd, hf.2⟩
  · induction d, hd using Nat.le_induction with
    | base => exact (pa_iff_binary_dnc O).mpr
    | succ d hd ih =>
      rintro ⟨f, ht, hf⟩
      exact ih (FiniteDNC.reduce hd hf ht)

end Positive_Trees
