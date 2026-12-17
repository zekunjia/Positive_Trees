module

public import Positive_Trees.ScheduleRequests
public import Positive_Trees.ProperEndpoint
public import Positive_Trees.Nonuniform

@[expose] public section

namespace Positive_Trees

open Encodable Translations

/-- With computable prefix words, a single common computable tail would
already suffice for a uniform table. -/
private theorem table_with_tail {O : Tapes} {x : RealCode} {w : ℕ → Word}
    (hx : computes O x) (hw : Total O (fun i => encode (w i))) :
    computes O (fun n => prepend (w n.unpair.1) x n.unpair.2) := by
  let W (n : ℕ) := Search.word n.unpair.1
  have pw : Primrec W := Search.pr_word.comp (Primrec.fst.comp Primrec.unpair)
  have len := Primrec.list_length.comp pw
  have pos := Primrec.snd.comp Primrec.unpair
  have shift := Primrec.nat_sub.comp pos len
  have read : Total O (fun n => (x n).toNat) := hx
  have input := (hw.comp Total.left).pair Total.right
  have tail := read.comp ((Total.prim shift).comp input)
  have pick := Primrec.ite ((Primrec.nat_lt.comp pos len).comp (Primrec.fst.comp Primrec.unpair))
    (((Primrec.dom_bool Bool.toNat).comp ((Primrec.list_getD false).comp pw pos)).comp
      (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)
  apply Nat.RecursiveIn.of_eq ((Total.prim pick).comp (input.pair tail))
  intro n
  by_cases h : n.unpair.2 < (w n.unpair.1).length <;>
    simp [tape, W, prepend, h, List.getD_eq_getElem?_getD]

theorem no_common_tail {O : Tapes} {C : ℕ → Tree}
    (no : ¬ ∃ y, computes O y ∧ ∀ i, Path (C i) (row y i)) :
    ¬ ∃ (x : RealCode) (w : ℕ → Word), computes O x ∧ Total O (fun i => encode (w i)) ∧
      ∀ i, Path (C i) (prepend (w i) x) := by
  rintro ⟨x, w, hx, hw, all⟩
  refine no ⟨_, table_with_tail hx hw, fun i => ?_⟩
  convert! all i using 1
  funext j
  simp only [row, Nat.unpair_pair]

namespace Deficiency

/-- A single scheduled array on the deficiency-two tree answers a uniformly
computable positive list separately, but cannot produce a table or even
prefix choices working for any one fixed row. -/
theorem scheduled_separate_but_not_uniform {M : Machine} (h : Optimal M) :
    ∃ c : ℕ → RealCode, Computable₂ c ∧ (∀ k, Closed (unpack (c k))) ∧
      (∀ k, 1 / 2 ≤ Fair.μ.real {x | Path (unpack (c k)) x}) ∧
      ∃ b G y, 1 ≤ b ∧ Scheduled (tree M 1) G y (Comb.schedule b) ∧
        (∀ k, ∃ w, computes {tape G} (translate w G) ∧
          ArraySolution (unpack (c k)) (translate w G)) ∧
        (∀ r, computes {tape G} r → ¬ PerfectInside (tree M 1) (unpack r)) ∧
        (∀ z, computes {tape G} z → (∀ j, Path (tree M 1) (row z j)) →
          (derived (Packet.arrayClosure z)).Finite) ∧
        (¬ ∃ z, computes {tape G} z ∧ ∀ k, Path (unpack (c k)) (row z k)) ∧
        ∀ r, ¬ ∃ w : ℕ → Word, Total {tape G} (fun k => encode (w k)) ∧
          ∀ k, Path (unpack (c k)) (prepend (w k) (row G r)) := by
  obtain ⟨z, hz, eq⟩ := computable_trees h.computable
  have hc : computes ∅ (z 1) := (computes_empty_iff _).mpr (hz.comp (.const 1) .id)
  have ht : Closed (unpack (z 1)) := (eq 1).symm ▸ closed M 1
  have hp : Positive (unpack (z 1)) := (eq 1).symm ▸ positive h 1
  obtain ⟨c, ce, cc, cw, solve⟩ := uniform_paths_compute_perfect hc ht hp
  rw [eq] at solve
  have mass (k) : 1 / 2 ≤ Fair.μ.real {x | Path (unpack (c k)) x} := by
    apply Fair.measure_ge_of_levels (cc k)
    intro n
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast cw k n
  obtain ⟨b, G, y, hb, hs, hi, more⟩ := scheduled_preserving
    (O := fun _ => ∅) (S := tree M) (d := fun _ => 0)
    (fun _ => Set.finite_empty) (fun _ => Packet.RealTapes.empty)
    (initial h) (closed M 1) (positive h 1) cc
    (fun k => ⟨1, fun n => by simpa only [pow_one] using cw k n⟩)
  have inv : Packet.invariant (tree M 1) 1 {tape G} := by simpa using hi 1
  have no : ¬ ∃ z, computes {tape G} z ∧ ∀ k, Path (unpack (c k)) (row z k) := by
    rintro ⟨a, ha, all⟩
    obtain ⟨r, hr, inside⟩ := solve _ _ ha all
    exact Packet.excludes inv r hr inside
  have read : computes {tape G} G := .oracle _ (Set.mem_singleton _)
  refine ⟨c, ce, cc, mass, b, G, y, hb, hs, ?_, Packet.excludes inv,
    fun _ => Packet.array_rank inv, no, ?_⟩
  · intro k
    obtain ⟨w, hw⟩ := more k
    exact ⟨w, computes_translate read w, hw⟩
  · rintro r ⟨w, hw, all⟩
    exact no_common_tail (C := fun k => unpack (c k)) no
      ⟨row G r, w, row_computes read r, hw, all⟩

end Deficiency
end Positive_Trees
