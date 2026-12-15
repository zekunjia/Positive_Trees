module

public import Positive_Trees.Packet

@[expose] public section

namespace Positive_Trees.Packet

open Hit Small

theorem region_clopen (a : Trace) : Clopen (region a) := by
  refine ⟨a.1, fun x y h => ?_⟩
  change seg x a.1 ∈ a.2 ↔ seg y a.1 ∈ a.2
  rw [bits_iff.mp h]

theorem clopen_iff (V : Set RealCode) : Clopen V ↔ ∃ a, uniform a ∧ region a = V := by
  classical
  constructor
  · rintro ⟨n, hn⟩
    let A := (Finset.univ : Finset (Hit.Group n)).filter (fun u => ∃ x ∈ V, bits n x = u)
    refine ⟨(n, A.toList.map List.ofFn), ?_, ?_⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact List.length_ofFn
    · ext x
      change seg x n ∈ A.toList.map List.ofFn ↔ x ∈ V
      rw [List.mem_map]
      constructor
      · rintro ⟨u, hu, he⟩
        obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
        exact (hn y x (bits_iff.mpr he)).mp hy
      · intro hx
        exact ⟨bits n x, Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x, hx, rfl⟩), rfl⟩
  · rintro ⟨a, _, rfl⟩
    exact region_clopen a

theorem clopen_countable : (Set.ofPred Clopen).Countable := by
  apply (Set.countable_range region).mono
  intro V hV
  obtain ⟨a, _, ha⟩ := (clopen_iff V).mp hV
  exact ⟨a, ha⟩

theorem coloring_countable (t : ℕ) : (Set.ofPred (@Coloring t)).Countable := by
  let _ : Countable {V : Set RealCode // Clopen V} := clopen_countable
  let fibers : {C : RealCode → Fin t // Coloring C} →
      Fin t → {V : Set RealCode // Clopen V} :=
    fun C c => ⟨{x | C.val x = c}, C.property c⟩
  apply Function.Injective.countable (f := fibers)
  intro C D h
  apply Subtype.ext
  funext x
  have he := congrArg Subtype.val (congrFun h (D.val x))
  change {y | C.val y = D.val x} = {y | D.val y = D.val x} at he
  exact (Set.ext_iff.mp he x).mpr rfl

theorem coloring_depth {t : ℕ} {C : RealCode → Fin t} (hc : Coloring C) :
    ∃ k : ℕ, ∀ x y, bits k x = bits k y → C x = C y := by
  classical
  unfold Coloring Clopen at hc
  choose k hk using hc
  refine ⟨Finset.univ.sup k, fun x y h => ?_⟩
  exact (hk (C y) x y (shorter (Finset.le_sup (f := k)
    (Finset.mem_univ (C y))) h)).mpr rfl

theorem selection_clopen {t n : ℕ} {H : Set RealCode} (hh : Clopen H)
    {C : RealCode → Fin t} (hc : Coloring C) (z : Hit.Group n → Fin t) :
    Clopen (selection H C z) := by
  obtain ⟨l, hl⟩ := hh
  obtain ⟨m, hm⟩ := coloring_depth hc
  refine ⟨max l (max m n), fun x y h => ?_⟩
  change (x ∉ H ∧ z (bits n x) = C x) ↔ (y ∉ H ∧ z (bits n y) = C y)
  rw [hl x y (shorter (by omega) h), hm x y (shorter (by omega) h),
    shorter (show n ≤ max l (max m n) by omega) h]

end Positive_Trees.Packet
