module

public import Positive_Trees.DegreeCoding

@[expose] public section

namespace Positive_Trees.Joint

open Fair MeasureTheory DegreeCoding

def spine (r : ℕ) (h : Bool) : RealCode :=
  fun k => if k = r then h else decide (k = r+1)

def point (r : ℕ) (h : Bool) (m : ℕ) : RealCode :=
  fun k => if k = r+2+m then true else spine r h k

def slot (r : ℕ) (h : Bool) (m : ℕ) : Word :=
  seg (point r h m) (r+2+m+1)

def reserved (r : ℕ) := cylinder (seg zeros (r+2))

def omitted (r : ℕ) (b : RealCode) := ⋃ m, cylinder (slot r (b m) m)

theorem slot_prim (r : ℕ) : Primrec₂ (slot r) := by
  have pos : Primrec (fun p : Bool × ℕ => r+2+p.2) :=
    Primrec.nat_add.comp (.const (r+2)) .snd
  have bit : Primrec₂ (fun (p : Bool × ℕ) k => point r p.1 p.2 k) :=
    (Primrec.ite (Primrec.eq.comp .snd (pos.comp .fst)) (.const true)
      (Primrec.ite (Primrec.eq.comp .snd (.const r)) (Primrec.fst.comp .fst)
        (Primrec.eq.comp .snd (.const (r+1))).decide)).to₂
  apply (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp pos)) bit).to₂.of_eq
  intro h m
  apply List.ext_getElem
  · simp [slot]
  · intro i hi hj
    simp [slot, seg, -List.ofFn_succ]

theorem point_mem (r : ℕ) (h : Bool) (m : ℕ) : point r h m ∈ cylinder (slot r h m) :=
  mem_seg.mpr rfl

theorem slot_init {r m n : ℕ} {h : Bool} {x : RealCode} (hx : x ∈ cylinder (slot r h m))
    (hn : n ≤ r+2+m) : seg x n = seg (spine r h) n := by
  apply seg_ext
  intro k hk
  have e := seg_eq_iff.mp (mem_seg.mp hx) k (by omega)
  simpa only [point, ite_eq_right (show k ≠ r+2+m by omega)] using e

private theorem last_bit {r m : ℕ} {h : Bool} {x : RealCode}
    (hx : x ∈ cylinder (slot r h m)) : x (r+2+m) = true := by
  simpa [point] using seg_eq_iff.mp (mem_seg.mp hx) (r+2+m) (by omega)

private theorem no_later {r m n : ℕ} {h g : Bool} {x : RealCode}
    (hx : x ∈ cylinder (slot r h m)) (hy : x ∈ cylinder (slot r g n)) : n ≤ m := by
  by_contra! hlt
  have e := seg_eq_iff.mp (slot_init hy le_rfl) (r+2+m) (by omega)
  simp [last_bit hx, spine, show r+2+m ≠ r by omega, show r+2+m ≠ r+1 by omega] at e

theorem unique_slot {r m n : ℕ} {h g : Bool} {x : RealCode}
    (hx : x ∈ cylinder (slot r h m)) (hy : x ∈ cylinder (slot r g n)) :
    m = n ∧ h = g := by
  have e := seg_eq_iff.mp ((slot_init hx (Nat.le_add_right _ _)).symm.trans
    (slot_init hy (Nat.le_add_right _ _))) r (by omega)
  exact ⟨le_antisymm (no_later hy hx) (no_later hx hy), by simpa [spine] using e⟩

theorem not_reserved {r m : ℕ} {h : Bool} {x : RealCode}
    (hx : x ∈ cylinder (slot r h m)) : x ∉ reserved r := by
  intro hr
  have e := seg_eq_iff.mp ((slot_init hx (Nat.le_add_right _ _)).symm.trans
    (mem_seg.mp hr)) (r+1) (by omega)
  simp [spine, zeros] at e

theorem first_slot {r n : ℕ} {h : Bool} {x : RealCode} (hn : r+2 ≤ n)
    (hx : seg x n = seg (spine r h) n) (hne : x ≠ spine r h) :
    ∃ m, n ≤ r+2+m ∧ x ∈ cylinder (slot r h m) := by
  have ex : ∃ k, x k ≠ spine r h k := Function.ne_iff.mp hne
  let k := Nat.find ex
  have hk : x k ≠ spine r h k := Nat.find_spec ex
  have hl : n ≤ k := le_of_not_gt fun hlt => hk (seg_eq_iff.mp hx k hlt)
  have ht : x k = true := by
    simpa [spine, show k ≠ r by omega, show k ≠ r+1 by omega] using hk
  refine ⟨k - (r+2), by omega, mem_seg.mpr (seg_ext fun j hj => ?_)⟩
  rw [point, Nat.add_sub_of_le (hn.trans hl)]
  split
  · rename_i e
    exact e.symm ▸ ht
  · exact not_not.mp (Nat.find_min ex (show j < k by omega))

theorem omitted_measurable (r : ℕ) (b : RealCode) : MeasurableSet (omitted r b) :=
  MeasurableSet.iUnion fun _ => (cylinder_clopen _).isClosed.measurableSet

theorem omitted_mass (r : ℕ) (b : RealCode) :
    μ.real (omitted r b) = 1 / (2 : ℝ)^(r+2) := by
  have hd : Pairwise (Function.onFun Disjoint (fun m => cylinder (slot r (b m) m))) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (unique_slot hx hy).1
  rw [omitted, Measure.real, measure_iUnion hd
    (fun _ => (cylinder_clopen _).isClosed.measurableSet),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _)]
  apply Eq.trans _ (hasSum_geometric_two' (1 / (2 : ℝ)^(r+2))).tsum_eq
  refine tsum_congr fun m => ?_
  change μ.real (cylinder (slot r (b m) m)) = _
  rw [cylinder_mass, slot, seg_length, div_div, div_div, ← mul_assoc, ← pow_succ, ← pow_add]
  rw [show r+2+m+1 = r+2+1+m by omega]

end Positive_Trees.Joint
