module

public import Positive_Trees.Principles
public import Positive_Trees.FlowCode
public import Positive_Trees.Comparison
public import Positive_Trees.Model

@[expose] public section

namespace Positive_Trees

theorem Positive.dimPos {T : Tree} (h : Positive T) : DimPos T := by
  obtain ⟨k,hk⟩ := (positive_iff_bound T).mp h
  exact ⟨1,1,k,le_rfl,le_rfl,hk⟩

/-- Every infinite binary tree can be encoded by a tree of measure zero satisfying the
finite cut bound at exponent `1/2`. -/
theorem dimension_without_measure {T : Tree} (hc : Closed T) (hi : InfiniteTree T) :
    Closed (Padding.pad T) ∧ DimPos (Padding.pad T) ∧ ¬ Positive (Padding.pad T) :=
  ⟨Padding.pad_closed hc, ⟨1,2,0,le_rfl,by decide,Padding.pad_bound hi 0⟩,
    Padding.not_positive T⟩

namespace Domain

structure FlowMaps (D : Domain) : Prop where
  encode : ∀ T, D.trees T → ∀ a b k, D.trees (Flow.codeTree T a b k)
  decode : ∀ p, D.reals p → ∀ a b k, D.trees (Flow.decodeTree p a b k)

structure Stable (D : Domain) : Prop extends Extraction D, PaddingMaps D, FlowMaps D

variable {D : Domain}

theorem WKL.preserve_bound (w : D.WKL) (f : D.FlowMaps)
    {T : Tree} (ht : D.trees T) (hc : Closed T)
    {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : Flow.Bound T a b k) :
    ∃ R, D.trees R ∧ PerfectInside T R ∧ Flow.Bound R a b (k+1) := by
  obtain ⟨p,hp,hpath⟩ := w _ (f.encode T ht a b k) (Flow.codeTree_closed T a b k)
    (Flow.codeTree_infinite hc ha hab hb)
  exact ⟨_,f.decode p hp a b k,Flow.decodeTree_spec ha hab hpath⟩

theorem WKL.dimension (w : D.WKL) (f : D.FlowMaps) : D.Plus DimPos := by
  rintro T ht hc ⟨a,b,k,ha,hab,hb⟩
  obtain ⟨R,hr,hi,hR⟩ := w.preserve_bound f ht hc ha hab hb
  exact ⟨R,hr,hi,a,b,k+1,ha,hab,hR⟩

theorem WKL.measure (w : D.WKL) (f : D.FlowMaps) : D.Plus Positive := by
  intro T ht hc hs
  obtain ⟨k,hk⟩ := (positive_iff_bound T).mp hs
  obtain ⟨R,hr,hi,hR⟩ := w.preserve_bound f ht hc le_rfl le_rfl hk
  exact ⟨R,hr,hi,(positive_iff_bound R).mpr ⟨k+1,hR⟩⟩

/-- In any domain closed under the stated reductions, each of the four tasks for trees
satisfying the finite cut bound is equivalent to weak König’s lemma. -/
theorem classification (h : D.Stable) :
    (D.Plus DimPos ↔ D.WKL) ∧ (D.Plain DimPos ↔ D.WKL) ∧
    (D.Minus DimPos ↔ D.WKL) ∧ (D.One DimPos ↔ D.WKL) := by
  have a : D.Plus DimPos → D.Plain DimPos := Plus.plain
  have b : D.Plain DimPos → D.Minus DimPos := fun p => p.minus h.toExtraction
  have c : D.Minus DimPos → D.One DimPos := fun p => p.one h.toExtraction
  have d : D.One DimPos → D.WKL := fun p => p.wkl h.toPaddingMaps
  have e : D.WKL → D.Plus DimPos := fun p => p.dimension h.toFlowMaps
  exact ⟨⟨d ∘ c ∘ b ∘ a, e⟩, ⟨d ∘ c ∘ b, a ∘ e⟩, ⟨d ∘ c, b ∘ a ∘ e⟩, ⟨d,c ∘ b ∘ a ∘ e⟩⟩

theorem Minus.measure_direct (p : D.Minus DimPos) : D.Minus Positive :=
  fun T ht hc hs => p T ht hc hs.dimPos

theorem Plain.measure_direct (p : D.Plain DimPos) : D.Plain Positive :=
  fun T ht hc hs => p T ht hc hs.dimPos

theorem dimension_implies_measure (h : D.Stable)
    (p : D.Plus DimPos ∨ D.Plain DimPos ∨ D.Minus DimPos) :
    D.Plus Positive ∧ D.Plain Positive ∧ D.Minus Positive := by
  obtain ⟨a,b,c,_⟩ := classification h
  have w := p.elim a.mp (fun q => q.elim b.mp c.mp)
  have u := w.measure h.toFlowMaps
  exact ⟨u,u.plain,u.plain.minus h.toExtraction⟩

/-- In a domain closed under the stated reductions, the positive perfect subtree
principle for measure together with failure of weak König’s lemma implies failure
of the sequence and both subtree principles for the finite cut bound. -/
theorem comparison_obstruction (h : D.Stable) (plus : D.Plus Positive) (nw : ¬D.WKL) :
    (D.Plus Positive ∧ D.Plain Positive ∧ D.Minus Positive) ∧
    ¬D.Plus DimPos ∧ ¬D.Plain DimPos ∧ ¬D.Minus DimPos := by
  obtain ⟨a,b,c,_⟩ := classification h
  exact ⟨⟨plus, plus.plain, plus.plain.minus h.toExtraction⟩,
    mt a.mp nw,mt b.mp nw,mt c.mp nw⟩

theorem full_stable : full.Stable :=
  ⟨full_extraction,full_padding,⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩⟩

def fromCodes (J : Set RealCode) : Domain :=
  ⟨fun T => ∃ z ∈ J, unpack z = T, fun x => x ∈ J⟩

theorem fromCodes_plain (J : Set RealCode) :
    (fromCodes J).Plain Positive ↔ PPlain J := by
  constructor
  · intro h z hz hc hp
    obtain ⟨_, ⟨r,hr,rfl⟩, pr⟩ := h _ ⟨z,hz,rfl⟩ hc hp
    exact ⟨r,hr,pr⟩
  · rintro h _ ⟨z,hz,rfl⟩ hc hp
    obtain ⟨r,hr,pr⟩ := h z hz hc hp
    exact ⟨_,⟨r,hr,rfl⟩,pr⟩

theorem fromCodes_minus (J : Set RealCode) :
    (fromCodes J).Minus Positive ↔ PMinus J := by
  constructor
  · exact fun h z hz => h _ ⟨z,hz,rfl⟩
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz

theorem fromCodes_plus (J : Set RealCode) :
    (fromCodes J).Plus Positive ↔ PPlus J := by
  constructor
  · intro h z hz hc hp
    obtain ⟨_, ⟨r,hr,rfl⟩,pr⟩ := h _ ⟨z,hz,rfl⟩ hc hp
    exact ⟨r,hr,pr⟩
  · rintro h _ ⟨z,hz,rfl⟩ hc hp
    obtain ⟨r,hr,pr⟩ := h z hz hc hp
    exact ⟨_,⟨r,hr,rfl⟩,pr⟩

end Domain
end Positive_Trees
