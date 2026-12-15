module

public import Positive_Trees.Hit
public import Positive_Trees.Rank

@[expose] public section

namespace Positive_Trees.Hit

def Clopen (H : Set RealCode) : Prop :=
  ∃ k : ℕ, ∀ x y, bits k x = bits k y → (x ∈ H ↔ y ∈ H)

def remove (H : Set RealCode) {L : ℕ} (A : Finset (Group L)) : Set RealCode :=
  {x | x ∈ H ∨ bits L x ∈ A}

def part (K H : Set RealCode) {n : ℕ} (v : Group n) : Set RealCode :=
  {x | x ∈ K ∧ x ∉ H ∧ bits n x = v}

variable {K H : Set RealCode} {n m L : ℕ}

theorem bits_iff {x y : RealCode} : bits n x = bits n y ↔ seg x n = seg y n := by
  rw [seg_eq_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.isLt⟩

theorem shorter {x y : RealCode} (hm : m ≤ n) (eq : bits n x = bits n y) :
    bits m x = bits m y :=
  funext fun i => congrFun eq ⟨i, i.isLt.trans_le hm⟩

theorem Clopen.remove_set (hh : Clopen H) (A : Finset (Group L)) :
    Clopen (remove H A) := by
  obtain ⟨k,hk⟩ := hh
  refine ⟨max k L, fun x y e => ?_⟩
  change (x ∈ H ∨ bits L x ∈ A) ↔ (y ∈ H ∨ bits L y ∈ A)
  exact or_congr (hk x y (shorter (le_max_left _ _) e))
    (by rw [shorter (le_max_right k L) e])

theorem part_infinite (hh : Clopen H) (v : Group n) :
    (part K H v).Infinite ↔ v ∈ occupied (derived K) H n := by
  rw [mem_occupied]
  obtain ⟨k,hk⟩ := hh
  constructor
  · intro h
    obtain ⟨x,hx⟩ := derived_nonempty.mpr h
    obtain ⟨y,hy,he⟩ := (hx (max n k)).nonempty
    have e := bits_iff.mpr (mem_seg.mp he)
    have sub : part K H v ⊆ K := fun _ hz => hz.1
    exact ⟨x,fun i => Set.Infinite.mono (Set.inter_subset_inter_left _ sub) (hx i),
      fun h' => hy.2.1 ((hk _ _ (shorter (le_max_right _ _) e)).mpr h'),
      (shorter (le_max_left _ _) e).symm.trans hy.2.2⟩
  · rintro ⟨x,hx,hout,rfl⟩
    apply (hx (max n k)).mono
    intro y hy
    have e := bits_iff.mpr (mem_seg.mp hy.2)
    exact ⟨hy.1, fun h => hout ((hk _ _ (shorter (le_max_right _ _) e)).mp h),
      shorter (le_max_left _ _) e⟩

theorem erase_finite (K : Set RealCode) (hh : Clopen H) (n : ℕ) :
    ∃ s : ℕ, ∀ L : ℕ, ∃ A : Finset (Group L), A.card ≤ s ∧
      occupied K (remove H A) n ⊆ occupied (derived K) H n := by
  classical
  let B := {v : Group n | v ∉ occupied (derived K) H n}
  let F := ⋃ v ∈ B, part K H v
  have hf : F.Finite := by
    apply (Set.toFinite B).biUnion
    intro v hv
    exact Set.not_infinite.mp (fun hi => hv ((part_infinite hh v).mp hi))
  refine ⟨hf.toFinset.card,fun L =>
    ⟨hf.toFinset.image (bits L),Finset.card_image_le,?_⟩⟩
  intro v hv
  obtain ⟨x,hx,he,rfl⟩ := mem_occupied.mp hv
  by_contra hout
  have hxf : x ∈ F :=
    Set.mem_biUnion (show bits n x ∈ B from hout)
      (show x ∈ part K H (bits n x) from ⟨hx,fun hh' => he (.inl hh'),rfl⟩)
  exact he (.inr (Finset.mem_image.mpr ⟨x,hf.mem_toFinset.mpr hxf,rfl⟩))

theorem retain_infinite (K : Set RealCode) (hh : Clopen H) (n s : ℕ) :
    ∃ N, ∀ L ≥ N, ∀ A : Finset (Group L), A.card ≤ s →
      occupied (derived K) H n ⊆ occupied K (remove H A) n := by
  classical
  let B := occupied (derived K) H n
  have sep : ∀ v : Group n, ∃ N, v ∈ B → ∀ L ≥ N, ∀ A : Finset (Group L),
      A.card ≤ s → v ∈ occupied K (remove H A) n := by
    intro v
    by_cases hv : v ∈ B
    · have hi := (part_infinite (K := K) hh v).mpr hv
      obtain ⟨F,hF,cF⟩ := hi.exists_subset_card_eq (s+1)
      obtain ⟨N,hN⟩ := separate F.finite_toSet
      refine ⟨N,fun _ L hL A ha => ?_⟩
      by_contra he
      have sub : F.image (bits L) ⊆ A := by
        intro w hw
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hk,hout,hv'⟩ := hF hx
        by_contra h'
        exact he (mem_occupied.mpr ⟨x,hk,fun h => h' (Or.resolve_left h hout),hv'⟩)
      have bad := (Finset.card_le_card sub).trans ha
      rw [Finset.card_image_of_injOn (hN L hL),cF] at bad
      omega
    · exact ⟨0,fun h => (hv h).elim⟩
  choose N hN using sep
  exact ⟨B.sup N, fun L hl A ha v hv =>
    hN v hv L ((Finset.le_sup (f := N) hv).trans hl) A ha⟩

end Positive_Trees.Hit
