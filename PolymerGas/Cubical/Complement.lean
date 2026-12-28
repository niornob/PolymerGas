import PolymerGas.Geometry.Dual
import Mathlib.Order.Interval.Finset.Fin

namespace PolymerGas.Cubical

variable {d : ℕ}

theorem prefix_compl (S : Finset (Fin d)) (i : Fin d) :
    (S.filter (fun j => j < i)).card + (((S.erase i)ᶜ : Finset (Fin d)).filter (fun j => j < i)).card = i.val := by
  let U : Finset (Fin d) := Finset.univ.filter (fun j => j < i)
  have hleft : S.filter (fun j => j < i) = U.filter (fun j => j ∈ S) := by
    ext j
    simp [U, and_comm]
  have hright : (Sᶜ : Finset (Fin d)).filter (fun j => j < i) = U.filter (fun j => j ∉ S) := by
    ext j
    simp [U, and_comm]
  have hpartition :
      (S.filter (fun j => j < i)).card +
          ((Sᶜ : Finset (Fin d)).filter (fun j => j < i)).card = U.card := by
    rw [hleft, hright]
    exact Finset.card_filter_add_card_filter_not (fun j => j ∈ S)
  have hcompl :
      (((S.erase i)ᶜ : Finset (Fin d)).filter (fun j => j < i)) =
        ((Sᶜ : Finset (Fin d)).filter (fun j => j < i)) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Finset.mem_compl, hji]
  rw [hcompl, hpartition]
  have hu : U = Finset.Iio i := by ext j; simp [U]
  rw [hu, Fin.card_Iio]

theorem compl_erase (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    ((S.erase i)ᶜ : Finset (Fin d)).erase i = Sᶜ := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [hi]
  · simp [Finset.mem_compl, hji]

end PolymerGas.Cubical
