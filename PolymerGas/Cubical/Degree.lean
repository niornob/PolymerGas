import PolymerGas.Cubical.Closure
import PolymerGas.Gas.Rooted
import Mathlib.Data.Fintype.BigOperators

/-! A cell meeting a fixed p-cell is specified by a corner on each cell
and its p directions. Multiple descriptions can occur on a small torus. -/

namespace PolymerGas.Cubical
open scoped Classical

variable {d L : ℕ} {p : ℤ}

def offset (L : ℕ) (S : Finset (Fin d)) (b : S → Bool) : Vertex d L :=
  fun i => if h : i ∈ S then (if b ⟨i,h⟩ then 1 else 0) else 0

theorem corner {x : Vertex d L} {c : Cube d L} (h : IsFace (x, ∅) c) :
    ∃ b : c.2 → Bool, x = c.1 + offset L c.2 b := by
  refine ⟨fun i => decide (x i.val ≠ c.1 i.val), ?_⟩
  funext i
  by_cases he : x i = c.1 i
  · by_cases hi : i ∈ c.2 <;> simp [offset, hi, he]
  · obtain ⟨hi, _, hx⟩ := (h.2 i).resolve_left he
    simpa [offset, hi, he] using (show x i = c.1 i + 1 from hx)

private abbrev Shape (d n : ℕ) :=
  ↥(Finset.univ.powersetCard n : Finset (Finset (Fin d)))

private abbrev Code (a : Cell d L p) :=
  (a.val.2 → Bool) × (Σ S : Shape d p.toNat, (S.val → Bool))

private def decode (a : Cell d L p) (b : Code a) : Cube d L :=
  (a.val.1 + offset L a.val.2 b.1 - offset L b.2.1.val b.2.2, b.2.1.val)

private theorem description (a c : Cell d L p) (h : (contact d L p).meet a c) :
    ∃ b : Code a, decode a b = c.val := by
  obtain ⟨x, ha, hc⟩ := (meet_iff_vertex a c).mp h
  obtain ⟨u, hu⟩ := corner ha
  obtain ⟨v, hv⟩ := corner hc
  have hs : c.val.2.card = p.toNat := by simpa using congrArg Int.toNat c.property
  let S : Shape d p.toNat := ⟨c.val.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
  refine ⟨(u, ⟨S, v⟩), Prod.ext ?_ rfl⟩
  exact sub_eq_of_eq_add (hu.symm.trans hv)

private theorem code_card (a : Cell d L p) :
    Fintype.card (Code a) = d.choose p.toNat * 4^p.toNat := by
  have ha : a.val.2.card = p.toNat := by simpa using congrArg Int.toNat a.property
  have hs (S : Shape d p.toNat) : S.val.card = p.toNat :=
    (Finset.mem_powersetCard.mp S.property).2
  rw [Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ha, hs,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_left_comm, ← mul_pow]
  rfl

theorem degree_bound (d L : ℕ) [NeZero L] (p : ℤ) :
    (contact d L p).DegreeLE (d.choose p.toNat * 4^p.toNat - 1) := by
  intro a
  let G := contact d L p
  let cell : Option (G.Neighbor a) → Cell d L p := fun o => o.elim a Subtype.val
  have hinj : Function.Injective cell := by
    rintro (_ | b) (_ | c) he
    · rfl
    · exact (c.property.2 he.symm).elim
    · exact (b.property.2 he).elim
    · exact congrArg some (Subtype.ext he)
  have he (o : Option (G.Neighbor a)) : ∃ b : Code a, decode a b = (cell o).val := by
    apply description
    cases o with
    | none => exact G.self a
    | some c => exact c.property.1
  let enc := fun o => Classical.choose (he o)
  have hi : Function.Injective enc := by
    intro x y h
    apply hinj
    apply Subtype.ext
    exact (Classical.choose_spec (he x)).symm.trans
      ((congrArg (decode a) h).trans (Classical.choose_spec (he y)))
  have hb := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_option, code_card] at hb
  exact Nat.le_sub_one_of_lt hb

end PolymerGas.Cubical
