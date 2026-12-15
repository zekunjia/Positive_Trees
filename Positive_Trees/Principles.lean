module

public import Positive_Trees.Paths
public import Positive_Trees.Flow
public import Positive_Trees.Padding

@[expose] public section

namespace Positive_Trees

def DimPos (T : Tree) : Prop :=
  ∃ a b k : ℕ, 1 ≤ a ∧ a ≤ b ∧ Flow.Bound T a b k

theorem dimPos_perfect {T : Tree} (ht : Closed T) (h : DimPos T) :
    ∃ R, PerfectInside T R ∧ DimPos R := by
  obtain ⟨a,b,k,ha,hab,hb⟩ := h
  obtain ⟨R,hr,cl,sub,split,hR⟩ := Flow.positive_perfect (T := T) (fun hp => ht hp) ha hab hb
  exact ⟨R,⟨sub,hr,(fun {_ _} hp => cl hp),split⟩,a,b,k+1,ha,hab,hR⟩

structure Domain where
  trees : Tree → Prop
  reals : RealCode → Prop

namespace Domain

variable (D : Domain)

def WKL : Prop := ∀ T, D.trees T → Closed T → InfiniteTree T →
  ∃ x, D.reals x ∧ Path T x

def One (size : Tree → Prop) : Prop := ∀ T, D.trees T → Closed T → size T →
  ∃ x, D.reals x ∧ Path T x

def Minus (size : Tree → Prop) : Prop := ∀ T, D.trees T → Closed T → size T →
  ∃ g, D.reals g ∧ ArraySolution T g

def Plain (size : Tree → Prop) : Prop := ∀ T, D.trees T → Closed T → size T →
  ∃ R, D.trees R ∧ PerfectInside T R

def Plus (size : Tree → Prop) : Prop := ∀ T, D.trees T → Closed T → size T →
  ∃ R, D.trees R ∧ PerfectInside T R ∧ size R

structure Extraction : Prop where
  read : ∀ g, D.reals g → D.reals (row g 0)
  split : ∀ R, D.trees R → Perfect R → D.reals (pathTable R)

structure PaddingMaps : Prop where
  pad : ∀ T, D.trees T → D.trees (Padding.pad T)
  project : ∀ x, D.reals x → D.reals (Padding.projectPath x)

variable {D} {size : Tree → Prop}

theorem Plus.plain (h : D.Plus size) : D.Plain size := by
  intro T ht hc hs
  obtain ⟨R,hr,hi,_⟩ := h T ht hc hs
  exact ⟨R,hr,hi⟩

theorem Plain.minus (h : D.Plain size) (e : D.Extraction) : D.Minus size := by
  intro T ht hc hs
  obtain ⟨R,hr,hsub,hp⟩ := h T ht hc hs
  have a := pathTable_solution hp
  exact ⟨_, e.split R hr hp, fun i n => hsub _ (a.1 i n), a.2⟩

theorem Minus.one (h : D.Minus size) (e : D.Extraction) : D.One size := by
  intro T ht hc hs
  obtain ⟨g,hg,paths,_⟩ := h T ht hc hs
  exact ⟨_, e.read g hg, paths 0⟩

theorem One.wkl (h : D.One DimPos) (p : D.PaddingMaps) : D.WKL :=
  Padding.reversal D.trees D.reals p.pad p.project fun U hu hc hb =>
    h U hu hc ⟨1,2,1,by decide,by decide,hb⟩

def full : Domain := ⟨fun _ => True, fun _ => True⟩

theorem full_wkl : full.WKL := by
  intro T _ hc hi
  obtain ⟨x,hx⟩ := infinite_path hc hi
  exact ⟨x,trivial,hx⟩

theorem full_extraction : full.Extraction :=
  ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem full_padding : full.PaddingMaps :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

end Domain
end Positive_Trees
