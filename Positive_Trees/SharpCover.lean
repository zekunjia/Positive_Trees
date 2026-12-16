module

public import Positive_Trees.SharpSearch
public import Positive_Trees.DNCPrograms
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace Positive_Trees.Sharp

open Packet.Program Nat.Partrec Nat.Partrec.Code Encodable

def covers (d : ℕ) (c : ℕ → RealCode) (ps : Programs) : Prop :=
  ∀ y, (∀ i, Path (unpack (c i)) (row y i)) → ∃ p ∈ ps, ComputesDNC d y p

@[simp] theorem raw_length (v : Cell) : (raw v).length = v.length := blockList_length _ _

theorem raw_bit (v : Cell) {j k : ℕ} (h : Nat.pair j k < v.length) :
    (raw v).getD (Nat.pair j k) false = (v.getD j []).getD k false := by
  unfold raw
  rw [blockList_get _ _ h, Nat.unpair_pair]

private theorem local_mark {d : ℕ} {a : Code} {c : ℕ → RealCode} {ps : Programs}
    (hd : 2 ≤ d) (ha : presents a c) (h : covers d c ps) (e : ℕ) (y : RealCode) :
    ∃ r, ∀ n ≥ r, ∀ v ∈ cells n, (∀ t < r, (raw v).getD t false = y t) →
      ∃ i < d, mark a ps i e v := by
  by_cases hy : ∀ j, Path (unpack (c j)) (row y j)
  · obtain ⟨p, hp, f, hf, hr⟩ := h y hy
    obtain ⟨r, hs⟩ := (run_prefix_iff Packet.RealTapes.empty p y e _).mp (hr e)
    refine ⟨r, fun n hn v hv hvy => ⟨f e, hf.1 e, Or.inr ⟨p, hp, ?_⟩⟩⟩
    have hlen := (mem_cells.mp hv).1
    apply evalPrefix_mono Packet.RealTapes.empty (hn.trans hlen.ge) _ hs
    rw [List.prefix_iff_eq_take, seg_length]
    apply List.ext_getElem (by simp [hlen, Nat.min_eq_left hn])
    intro j hj _
    rw [seg_length] at hj
    simpa [List.getD_eq_getElem?_getD, hj.trans_le hn, hlen, seg] using (hvy j hj).symm
  · unfold Path unpack at hy
    push Not at hy
    obtain ⟨j, k, hjk⟩ := hy
    have he : encode false ∈ eval a (Nat.pair j (encode (seg (row y j) k))) := by
      rw [ha, Bool.eq_false_iff.mpr hjk]
      exact Part.mem_some _
    obtain ⟨s, hs⟩ := evaln_complete.mp he
    let r := s + j + k + Nat.pair j k + 1
    refine ⟨r, fun n hn v hv hvy => ⟨0, by omega, Or.inl ?_⟩⟩
    obtain ⟨hl, hw⟩ := mem_cells.mp hv
    have hj : j < n := by unfold r at hn; omega
    have hk : k < n := by unfold r at hn; omega
    refine ⟨j, hl.symm ▸ hj, k, hl.symm ▸ hk, ?_⟩
    have hh : (v.getD j []).take k = seg (row y j) k := by
      apply List.ext_getElem (by rw [List.length_take, hw j hj, seg_length, Nat.min_eq_left hk.le])
      intro t _ ht
      rw [seg_length] at ht
      have hpair : Nat.pair j t < r := by
        have := Nat.pair_lt_pair_right j ht
        unfold r
        omega
      have hv' := hvy _ hpair
      rw [raw_bit v (hpair.trans_le (hn.trans hl.ge))] at hv'
      have ht' := (ht.trans hk).trans_le (hw j hj).ge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht'] at hv'
      simpa [seg, row] using hv'
    rw [hh]
    exact evaln_mono (by unfold r at hn; omega) hs

/-- A covering list yields a common finite stage on all square arrays.
Off the product of the path sets a rejected prefix suffices. -/
theorem cover_stage {d : ℕ} {a : Code} {c : ℕ → RealCode} {ps : Programs}
    (hd : 2 ≤ d) (ha : presents a c) (h : covers d c ps) (e : ℕ) :
    ∃ n, ∀ v ∈ cells n, ∃ i < d, mark a ps i e v := by
  choose r hr using local_mark hd ha h e
  let U (y : RealCode) :=
    (Finset.range (r y) : Set ℕ).pi fun j => {y j}
  have ho (y : RealCode) : IsOpen (U y) :=
    isOpen_set_pi (Finset.range (r y)).finite_toSet fun _ _ => isOpen_discrete _
  have hc : Set.univ ⊆ ⋃ y, U y :=
    fun y _ => Set.mem_iUnion.mpr ⟨y, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s.sup r, fun v hv => ?_⟩
  obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (fun t => (raw v).getD t false)))
  exact hr y _ (Finset.le_sup hy) v hv fun t ht => he t (Finset.mem_range.mpr ht)

theorem valid_not_outside {a : Code} {c : ℕ → RealCode} {v : Cell}
    (ha : presents a c) (hc : ∀ j, Closed (unpack (c j)))
    (h : ∀ j < v.length, unpack (c j) (v.getD j [])) : ¬outside a v := by
  rintro ⟨j, hj, k, _, he⟩
  have ht := hc j (List.take_prefix k _) (h j hj)
  have hh := evaln_sound he
  rw [ha, Part.mem_some_iff] at hh
  exact Bool.false_ne_true ((Encodable.encode_injective hh).trans ht)

theorem mark_sound {a : Code} {ps : Programs} {v : Cell} {i e : ℕ}
    (h : mark a ps i e v) (hv : ¬outside a v) :
    ∃ p ∈ ps, ∀ y : RealCode, seg y v.length = raw v → i ∈ run y p e := by
  obtain ⟨p, hp, he⟩ := h.resolve_left hv
  exact ⟨p, hp, fun y hy => evalPrefix_sound Packet.RealTapes.empty
    (by rw [raw_length]; exact hy) he⟩

end Positive_Trees.Sharp
