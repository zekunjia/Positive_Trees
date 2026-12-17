module

public import Positive_Trees.ProperMachine

@[expose] public section

namespace Positive_Trees.Deficiency

open Positive_Trees.Small

private def value (p : Word) : ℕ :=
  p.foldr (fun b n => b.toNat + 2 * n) 0

private theorem value_prim : Primrec value := by
  have h : Primrec₂ (fun (_ : Word) (a : Bool × ℕ) => a.1.toNat + 2 * a.2) :=
    Primrec.nat_add.comp ((Primrec.dom_bool Bool.toNat).comp (Primrec.fst.comp .snd))
      (Primrec.nat_mul.comp (.const 2) (Primrec.snd.comp .snd))
  exact Primrec.list_foldr .id (.const 0) h

private theorem value_onto {n m : ℕ} (h : m < 2^n) :
    ∃ p, p.length = n ∧ value p = m := by
  induction n generalizing m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    change 0 = m
    simp at h
    omega
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨p, hp, hv⟩ := ih (m := m / 2) (by omega)
    refine ⟨decide (m % 2 = 1) :: p, by simp [hp], ?_⟩
    change (decide (m % 2 = 1)).toNat + 2 * value p = m
    rw [hv]
    by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega

/-- At index i request the trace with savings 2i+3, paying i+1 for its tag. -/
private def entry (i : ℕ) (p : Word) (a : Trace) : Option (Word × Word) :=
  if p.length = a.1 - (2*i+3) then some (tag i p, a.2.getD (value p) []) else none

private theorem entry_prim :
    Primrec (fun z : ℕ × Word × Trace => entry z.1 z.2.1 z.2.2) := by
  let A := ℕ × Word × Trace
  have i : Primrec (fun z : A => z.1) := .fst
  have p : Primrec (fun z : A => z.2.1) := Primrec.fst.comp .snd
  have a : Primrec (fun z : A => z.2.2) := Primrec.snd.comp .snd
  have n := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) i) (.const 3)
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp p)
    (Primrec.nat_sub.comp (Primrec.fst.comp a) n))
    (Primrec.option_some.comp ((tag_prim.comp i p).pair
      ((Primrec.list_getD []).comp (Primrec.snd.comp a) (value_prim.comp p)))) (.const none)

private def decoder (f : ℕ → Trace) : Machine := fun n =>
  entry n.unpair.1 (Search.word n.unpair.2) (f (2*n.unpair.1))

private theorem decoder_computable {f : ℕ → Trace} (hf : Computable f) :
    Computable (decoder f) := by
  have i := Primrec.fst.comp Primrec.unpair
  have p := Search.pr_word.comp (Primrec.snd.comp Primrec.unpair)
  have n := Primrec.nat_mul.comp (.const 2) i
  exact entry_prim.to_comp.comp (i.to_comp.pair (p.to_comp.pair (hf.comp n.to_comp)))

private theorem decoder_spec {f : ℕ → Trace} {q v : Word} :
    Describes (decoder f) q v ↔
      ∃ i p, q = tag i p ∧ p.length = (f (2*i)).1 - (2*i+3) ∧
        v = (f (2*i)).2.getD (value p) [] := by
  constructor
  · rintro ⟨n, hn⟩
    unfold decoder entry at hn
    split at hn
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
      exact ⟨_, _, rfl, by assumption, rfl⟩
    · contradiction
  · rintro ⟨i, p, rfl, h, rfl⟩
    exact ⟨Nat.pair i (Encodable.encode p), by simp [decoder, entry, h]⟩

private theorem decoder_free (f : ℕ → Trace) : Free (decoder f) := by
  intro p v q w hp hq le
  obtain ⟨i, a, rfl, ha, rfl⟩ := decoder_spec.mp hp
  obtain ⟨j, b, rfl, hb, rfl⟩ := decoder_spec.mp hq
  obtain ⟨rfl, h⟩ := tag_prefix.mp le
  rw [h.eq_of_length (ha.trans hb.symm)]

private theorem compress {f : ℕ → Trace} (i : ℕ) (hv : Valid (2*i) (f (2*i)))
    {v : Word} (hm : v ∈ (f (2*i)).2) :
    ∃ q, Describes (decoder f) q v ∧ q.length + i + 2 ≤ v.length := by
  let a := f (2*i)
  have he : v.length = a.1 := hv.1 _ hm
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (show v ∈ a.2 from hm)
  have hsize : 2^(2*i+3) * a.2.length ≤ 2^a.1 := hv.2
  have hk : 2*i+3 ≤ a.1 := by
    have := le_trans (Nat.le_mul_of_pos_right _ (show 0 < a.2.length by omega)) hsize
    exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp this
  have hlt : j < 2^(a.1-(2*i+3)) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(2*i+3)))
    rw [← pow_add, Nat.add_sub_of_le hk]
    exact (Nat.mul_lt_mul_of_pos_left hj (by positivity)).trans_le hsize
  obtain ⟨p, hl, hp⟩ := value_onto hlt
  refine ⟨tag i p, decoder_spec.mpr ⟨i, p, rfl, hl, ?_⟩, ?_⟩
  · change v = a.2.getD (value p) []
    rw [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, eq]
  · rw [tag_length]
    omega

/-- Some member of every computable sequence of small traces misses
all paths with a given deficiency bound. -/
theorem avoid {M : Machine} (h : Optimal M) (i : ℕ) {f : ℕ → Trace}
    (hf : Computable f) (hv : ∀ n, Valid n (f n)) :
    ∃ e, ∀ x, Path (tree M i) x → seg x (f e).1 ∉ (f e).2 := by
  obtain ⟨d, hd⟩ := h.simulate _ (decoder_computable hf) (decoder_free f)
  let k := d + i
  refine ⟨2*k, fun x hx hm => ?_⟩
  obtain ⟨q, hq, hl⟩ := compress (f := f) k (hv (2*k)) hm
  obtain ⟨p, hp, hlen⟩ := hd _ _ hq
  have := path_iff.mp hx _ p hp
  rw [seg_length] at hl
  unfold k at hl this
  omega

/-- A passing enumerable family supplies traces with unbounded savings,
contradicting safety for any one fixed deficiency bound. -/
theorem initial {M : Machine} (h : Optimal M) (i : ℕ) :
    Packet.invariant (tree M i) 0 ∅ := by
  intro E _ he hs hp
  obtain ⟨f, hf, hv⟩ := Packet.trace_search he (Packet.small_traces hp)
  obtain ⟨k, hk⟩ := avoid h i hf (fun n => (hv n).1)
  obtain ⟨x, hx, hm⟩ := hs (f k) (hv k).1.1 (hv k).2
  exact hk x hx hm

end Positive_Trees.Deficiency
