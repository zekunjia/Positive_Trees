module

public import Positive_Trees.FrameBridge
public import Positive_Trees.Clopens

@[expose] public section

namespace Positive_Trees.Packet.Program

variable {O : Tapes}

def reports (e : Program O) (G : RealCode) (a : Small.Trace) : Prop :=
  ∃ i : ℕ, 1 ∈ run G e (Encodable.encode (a, i))

def canonical (e : Program O) (G : RealCode) : Family :=
  fun V => ∃ a, uniform a ∧ region a ⊆ V ∧ reports e G a

theorem canonical_upward (e : Program O) (G : RealCode) : upward (canonical e G) := by
  rintro U V _ _ hUV ⟨a, ha, sub, rep⟩
  exact ⟨a, ha, sub.trans hUV, rep⟩

variable {E F : Family} {e : Program O} {G : RealCode}

theorem canonical_iff (hv : e.verifies G E) (hu : upward E)
    {V : Set RealCode} (hV : Hit.Clopen V) : canonical e G V ↔ E V := by
  constructor
  · rintro ⟨a, ha, sub, rep⟩
    exact hu (region a) V (region_clopen a) hV sub ((hv a ha).mpr rep)
  · intro h
    obtain ⟨a, ha, rfl⟩ := (clopen_iff V).mp hV
    exact ⟨a, ha, Set.Subset.rfl, (hv a ha).mp h⟩

private theorem failure_eq (agree : ∀ V, Hit.Clopen V → (E V ↔ F V))
    {H : Set RealCode} (hh : Hit.Clopen H) {t : ℕ}
    {C : RealCode → Fin t} (hc : Coloring C) (n : ℕ) :
    failure E H n C = failure F H n C := by
  classical
  ext z
  simp only [failure, Finset.mem_filter, agree _ (selection_clopen hh hc z)]

theorem test_congr (agree : ∀ V, Hit.Clopen V → (E V ↔ F V))
    {H : Set RealCode} (hh : Hit.Clopen H) (t p q n d : ℕ) :
    test E H t p q n d ↔ test F H t p q n d := by
  induction d generalizing H with
  | zero =>
    rw [test, test]
    refine forall_congr' fun C => imp_congr_right fun hc => ?_
    rw [failure_eq agree hh hc]
  | succ d ih =>
    rw [test, test]
    exact forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => forall_congr' fun A =>
        imp_congr_right fun _ => ih (hh.remove_set A)

theorem passes_congr (agree : ∀ V, Hit.Clopen V → (E V ↔ F V)) (d : ℕ) :
    passes E d ↔ passes F d := by
  have empty : Hit.Clopen ∅ := ⟨0, fun _ _ _ => Iff.rfl⟩
  unfold passes
  simp only [test_congr agree empty]

theorem bad_iff (S : Tree) (d : ℕ) (e : Program O) (G : RealCode) :
    bad S d e G ↔ e.verifies G (canonical e G) ∧ safe (canonical e G) S ∧
      passes (canonical e G) (d+1) := by
  constructor
  · rintro ⟨E, hv, hu, hs, hp⟩
    have agree (V) (hV : Hit.Clopen V) := canonical_iff hv hu hV
    exact ⟨fun a ha => (agree _ (region_clopen a)).trans (hv a ha),
      fun a ha h => hs a ha ((agree _ (region_clopen a)).mp h),
      (passes_congr agree (d+1)).mpr hp⟩
  · rintro ⟨hv, hs, hp⟩
    exact ⟨canonical e G, hv, canonical_upward e G, hs, hp⟩

end Positive_Trees.Packet.Program
