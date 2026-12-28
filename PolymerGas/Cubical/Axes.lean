import PolymerGas.Cubical.Signs
import Mathlib.Data.Fin.Tuple.Basic

/-! Appending a last direction for a product with a circle. -/

namespace PolymerGas.Cubical

variable {d : ℕ}

private def incl (d : ℕ) : Fin d ↪ Fin (d+1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩

private theorem miss (S : Finset (Fin d)) : Fin.last d ∉ S.map (incl d) := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp h
  exact (Fin.castSucc_lt_last i).ne he

def axes (S : Finset (Fin d)) (v : Bool) : Finset (Fin (d+1)) :=
  if v then insert (Fin.last d) (S.map (incl d)) else S.map (incl d)

@[simp] theorem axes_old (S : Finset (Fin d)) (v : Bool) (i : Fin d) :
    i.castSucc ∈ axes S v ↔ i ∈ S := by
  have he : i.castSucc ∈ S.map (incl d) ↔ i ∈ S := Finset.mem_map' _
  cases v <;> simp [axes, he, (Fin.castSucc_lt_last i).ne]

@[simp] theorem axes_last (S : Finset (Fin d)) (v : Bool) :
    Fin.last d ∈ axes S v ↔ v = true := by
  cases v
  · exact iff_of_false (miss S) (by decide)
  · simp [axes]

theorem axes_card (S : Finset (Fin d)) (v : Bool) :
    (axes S v).card = S.card + (if v then 1 else 0) := by
  cases v <;> simp [axes, Finset.card_insert_of_notMem (miss S)]

theorem axes_erase (S : Finset (Fin d)) (v : Bool) (i : Fin d) :
    (axes S v).erase i.castSucc = axes (S.erase i) v := by
  ext j
  cases j using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last i).ne.symm]
  | cast j => simp

theorem axes_end (S : Finset (Fin d)) : (axes S true).erase (Fin.last d) = axes S false := by
  exact Finset.erase_insert (miss S)

variable (R : Type) [CommRing R]

theorem coeff_old (S : Finset (Fin d)) (v : Bool) (i : Fin d) :
    coeff R (axes S v) i.castSucc = coeff R S i := by
  have he : (axes S v).filter (fun j => j < i.castSucc) =
      axes (S.filter (fun j => j < i)) false := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [not_lt.mpr (Fin.castSucc_lt_last i).le]
    | cast j => simp
  simp [coeff, he, axes_card]

theorem coeff_last (S : Finset (Fin d)) (v : Bool) :
    coeff R (axes S v) (Fin.last d) = if v then (-1 : R)^S.card else 0 := by
  have he : (axes S v).filter (fun j => j < Fin.last d) = axes S false := by
    ext j
    cases j using Fin.lastCases with
    | last => simp
    | cast j => simp
  simp [coeff, he, axes_card]

end PolymerGas.Cubical
