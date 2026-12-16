module

public import Positive_Trees.JointCells

@[expose] public section

namespace Positive_Trees.Joint

open Encodable Fair List MeasureTheory Nat.Partrec Nat.Partrec.Code DegreeCoding

def rowTree (a : Code) (r i : ℕ) (b : RealCode) (w : Word) : Prop :=
  valid a (r+2) i w ∧ ∀ m < w.length, ¬slot r (b m) m <+: w

theorem row_prim (a : Code) (r : ℕ) {b : ℕ → ℕ → Bool} (hb : Primrec₂ b) :
    PrimrecRel (fun i => rowTree a r i (b i)) := by
  have pref : PrimrecRel (fun u v : Word => u <+: v) := by
    refine (Primrec.eq.comp .fst
      (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).primrecRel.of_eq ?_
    exact fun _ _ => List.prefix_iff_eq_take.symm
  have test : PrimrecRel (fun m (p : ℕ × Word) => ¬slot r (b p.1 m) m <+: p.2) :=
    (pref.comp ((slot_prim r).comp (hb.comp (Primrec.fst.comp .snd) .fst) .fst)
      (Primrec.snd.comp .snd)).not
  apply (((valid_prim a (r+2)).comp .fst .snd).and (test.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp .snd)) .id)).primrecRel.of_eq
  simp [rowTree]

theorem row_closed (a : Code) (r i : ℕ) (b : RealCode) : Closed (rowTree a r i b) := by
  intro u v h hv
  exact ⟨valid_closed a _ i h hv.1, fun m hm hs =>
    hv.2 m (hm.trans_le h.length_le) (hs.trans h)⟩

theorem row_path {a : Code} {r i : ℕ} {b x : RealCode} :
    Path (rowTree a r i b) x ↔ Path (valid a (r+2) i) x ∧ x ∉ omitted r b := by
  constructor
  · intro hx
    refine ⟨fun n => (hx n).1, fun h => ?_⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    have he := mem_seg.mp hm
    exact (hx (r+2+m+1)).2 m (by rw [seg_length]; omega) (by rw [he]; exact prefix_refl _)
  · rintro ⟨hx, hn⟩ n
    exact ⟨hx n, fun m _ hs => hn (Set.mem_iUnion.mpr ⟨m, cyl_anti hs (mem_seg.mpr rfl)⟩)⟩

theorem retained {a : Code} {r i m : ℕ} {b : RealCode} {h : Bool} (hne : h ≠ b m) :
    cylinder (slot r h m) ⊆ {x | Path (rowTree a r i b) x} := by
  intro x hx
  refine row_path.mpr ⟨outside a _ i (not_reserved hx), fun hn => ?_⟩
  obtain ⟨n, hy⟩ := Set.mem_iUnion.mp hn
  obtain ⟨rfl, he⟩ := unique_slot hx hy
  exact hne he

def coded (a : Code) (i : ℕ) := ∀ j, ∃ s, encode true ∈ eval a (Nat.pair i (Nat.pair j s))

theorem row_mass (a : Code) (r i : ℕ) (b : RealCode) :
    1 - 1 / ((2^(r+1) : ℕ) : ℝ) ≤ μ.real {x | Path (rowTree a r i b) x} ∧
    (μ.real {x | Path (rowTree a r i b) x} = 1 - 1 / ((2^(r+1) : ℕ) : ℝ) ↔ coded a i) := by
  have sub : omitted r b ⊆ {x | Path (valid a (r+2) i) x} := by
    intro x hx
    obtain ⟨_, h⟩ := Set.mem_iUnion.mp hx
    exact outside a _ i (not_reserved h)
  have eq : {x | Path (rowTree a r i b) x} =
      {x | Path (valid a (r+2) i) x} \ omitted r b := Set.ext fun _ => row_path
  have hr : 1 - 1 / ((2^(r+1) : ℕ) : ℝ) =
      1 - 1 / ((2^(r+2) : ℕ) : ℝ) - 1 / (2 : ℝ)^(r+2) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) (r+1), ← div_div]
    linarith
  rw [eq, measureReal_sdiff sub (omitted_measurable _ _), omitted_mass, hr,
    sub_left_inj, sub_le_sub_iff_right]
  exact mass a (r+2) i

end Positive_Trees.Joint
