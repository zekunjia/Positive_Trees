module

public import Positive_Trees.Packet
public import Positive_Trees.Relative

@[expose] public section

namespace Positive_Trees.Packet

open Encodable Small

def arrayClosure (g : RealCode) : Set RealCode :=
  {x | ∀ n, ∃ j, seg (row g j) n = seg x n}

theorem row_mem_closure (g : RealCode) (j : ℕ) : row g j ∈ arrayClosure g :=
  fun _ => ⟨j, rfl⟩

theorem array_hit (g : RealCode) (a : Trace) :
    hits (arrayClosure g) (region a) ↔ ∃ j, seg (row g j) a.1 ∈ a.2 := by
  constructor
  · rintro ⟨x, hx, ha⟩
    obtain ⟨j, hj⟩ := hx a.1
    exact ⟨j, by rw [hj]; exact ha⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, row_mem_closure g j, hj⟩

namespace ArrayCheck

open Total

variable {O : Tapes} {h : ℕ → ℕ}

private theorem rel_rec (v : ℕ → ℕ → ℕ) (b : ℕ) (hb : ∀ j, v j 0 = b)
    (hs : ∀ j n, v j (n+1) = h (Nat.pair j (Nat.pair n (v j n))))
    (hh : Total O h) : Total O (fun p => v p.unpair.1 p.unpair.2) := by
  have hc : Total O (fun _ => b) := prim (Primrec.const b)
  apply (Nat.RecursiveIn.prec hc hh).of_eq
  intro p
  simp only
  generalize p.unpair = q
  obtain ⟨j, n⟩ := q
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    simp only [Part.bind_eq_bind] at ih
    simp [ih, hs]

private def extendCode (p : ℕ) : ℕ :=
  encode (((Encodable.decode p.unpair.1 : Option Word).getD []) ++
    [decide (p.unpair.2 = 1)])

private theorem extend_prim : Primrec extendCode :=
  Primrec.encode.comp (Primrec.list_concat.comp
    (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (.const ([] : Word)))
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 1)).decide)

private def update (g : RealCode) (p : ℕ) : ℕ :=
  extendCode (Nat.pair p.unpair.2.unpair.2 (row g p.unpair.1 p.unpair.2.unpair.1).toNat)

private theorem rel_update {g : RealCode} (hg : computes O g) : Total O (update g) := by
  have hl : Total O (fun p => p.unpair.1) := prim (Primrec.fst.comp Primrec.unpair)
  have hr : Total O (fun p => p.unpair.2) := prim (Primrec.snd.comp Primrec.unpair)
  have hb : Total O (fun p => (g p).toNat) := hg
  exact (prim extend_prim).comp ((hr.comp hr).pair (hb.comp (hl.pair (hl.comp hr))))

private def segments (g : RealCode) (p : ℕ) : ℕ :=
  encode (seg (row g p.unpair.1) p.unpair.2)

private theorem rel_segments {g : RealCode} (hg : computes O g) : Total O (segments g) := by
  apply rel_rec (fun j n => encode (seg (row g j) n)) (encode ([] : Word))
    (by intro j; simp [seg]) _ (rel_update hg)
  intro j n
  have he : seg (row g j) (n+1) = seg (row g j) n ++ [row g j n] := by
    unfold seg
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  rw [he]
  simp only [update, extendCode, Nat.unpair_pair, encodek, Option.getD_some]
  cases row g j n <;> rfl

theorem read_segment {x : RealCode} (hx : computes O x) :
    Total O (fun n => encode (seg x n)) := by
  let g : RealCode := fun p => x p.unpair.2
  have hg : computes O g := Total.comp (f := fun n => (x n).toNat) hx Total.right
  have hrow : row g 0 = x := by funext n; simp [row, g]
  have ans := (rel_segments hg).comp ((Total.const 0).pair (Total.prim Primrec.id))
  simpa only [segments, Nat.unpair_pair, hrow, id] using ans

private def readPair (n : ℕ) : Trace × ℕ :=
  (Encodable.decode n).getD ((0,[]),0)

private theorem read_prim : Primrec readPair :=
  Primrec.option_getD.comp .decode (.const ((0,[]),0))

private def request (n : ℕ) : ℕ :=
  Nat.pair (readPair n).2 (readPair n).1.1

private theorem request_prim : Primrec request :=
  Primrec₂.natPair.comp (Primrec.snd.comp read_prim) (Primrec.fst.comp (Primrec.fst.comp read_prim))

private def verify (p : ℕ) : ℕ :=
  if (Encodable.decode p.unpair.2 : Option Word).getD [] ∈ (readPair p.unpair.1).1.2
    then 1 else 0

private theorem verify_prim : Primrec verify := by
  have hm : PrimrecRel (fun (ws : List Word) (v : Word) => v ∈ ws) :=
    (Primrec.eq.exists_mem_list).of_eq (by simp)
  exact Primrec.ite
    (hm.comp
      (Primrec.snd.comp (Primrec.fst.comp (read_prim.comp (Primrec.fst.comp Primrec.unpair))))
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
        (.const ([] : Word))))
    (.const 1) (.const 0)

private def program (g : RealCode) : PF :=
  fun n => Part.some (verify (Nat.pair n (segments g (request n))))

private theorem program_relative {g : RealCode} (hg : computes O g) :
    Nat.RecursiveIn O (program g) :=
  (prim verify_prim).comp ((prim Primrec.id).pair ((rel_segments hg).comp (prim request_prim)))

private theorem program_spec (g : RealCode) (a : Trace) (j : ℕ) :
    1 ∈ program g (encode (a,j)) ↔ seg (row g j) a.1 ∈ a.2 := by
  simp only [program, verify, segments, request, readPair, Nat.unpair_pair, encodek,
    Option.getD_some, Part.mem_some_iff]
  split <;> simp_all

end ArrayCheck

theorem array_hits_enumerable {O : Tapes} {g : RealCode} (hg : computes O g) :
    enumerable O (hits (arrayClosure g)) := by
  refine ⟨ArrayCheck.program g, ArrayCheck.program_relative hg, fun a _ => ?_⟩
  rw [array_hit]
  exact exists_congr fun j => (ArrayCheck.program_spec g a j).symm

/-- Under the invariant at depth `d`, the closure of any `O`-computable sequence of
paths through `S` has finite `d`th Cantor–Bendixson derivative. -/
theorem array_rank {S : Tree} {O : Tapes} {d : ℕ} (h : invariant S d O)
    {g : RealCode} (hg : computes O g) (hp : ∀ j, Path S (row g j)) :
    (iterDeriv (arrayClosure g) d).Finite := by
  apply Set.not_infinite.mp
  intro hi
  apply h _ (hits_upward _) (array_hits_enumerable hg) _ ((hits_pass _ _).mpr hi)
  intro a _ ha
  obtain ⟨j, hj⟩ := (array_hit g a).mp ha
  exact ⟨row g j, hp j, hj⟩

end Positive_Trees.Packet
