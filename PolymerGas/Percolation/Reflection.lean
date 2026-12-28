import PolymerGas.Cubical.Boundary
import PolymerGas.Percolation.SignedCells

/-! Reflection reverses the active edge and interchanges its two faces. -/
namespace PolymerGas.Cubical
open Gauge
noncomputable section

variable {d L : ℕ} (j : Fin d)

def reflectCube (c : Cube d L) : Cube d L :=
  (fun i => if i = j then -c.1 i - (if j ∈ c.2 then 1 else 0) else c.1 i, c.2)

theorem reflectCube_twice (c : Cube d L) : reflectCube j (reflectCube j c) = c := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : i = j <;> simp [reflectCube, h]

def reflectCell (d L : ℕ) (j : Fin d) (p : ℤ) : Equiv.Perm (Cell d L p) where
  toFun c := ⟨reflectCube j c.val, c.property⟩
  invFun c := ⟨reflectCube j c.val, c.property⟩
  left_inv c := Subtype.ext (reflectCube_twice j c.val)
  right_inv c := Subtype.ext (reflectCube_twice j c.val)

theorem reflect_face (c : Cube d L) (i : Fin d) (hi : i ∈ c.2) (t : ZMod L) :
    face (reflectCube j c) i t =
      reflectCube j (face c i (if i = j then 1-t else t)) := by
  refine Prod.ext ?_ rfl
  funext k
  by_cases h : i = j
  · subst i
    by_cases hk : k = j
    · subst k
      simp [reflectCube, face, hi]
      ring
    · simp [reflectCube, face, hk, Pi.single_eq_of_ne]
  · by_cases hk : k = j
    · subst k
      simp [reflectCube, face, h, Ne.symm h, Pi.single_eq_of_ne]
    · simp [reflectCube, face, h, hk]

variable (R : Type) [CommRing R]

def reflectSign (S : Finset (Fin d)) : R := if j ∈ S then -1 else 1

theorem reflect_entry (a c : Cube d L) :
    entry R (reflectCube j a) (reflectCube j c) =
      reflectSign j R a.2 * reflectSign j R c.2 * entry R a c := by
  have hinj : Function.Injective (reflectCube j : Cube d L → Cube d L) :=
    (show Function.Involutive (reflectCube j : Cube d L → Cube d L) from
      reflectCube_twice j).injective
  unfold entry diff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change coeff R c.2 i * _ = _
  by_cases hi : i ∈ c.2
  · rw [reflect_face j c i hi, reflect_face j c i hi]
    simp only [hinj.eq_iff]
    by_cases he : c.2.erase i = a.2
    · by_cases h : i = j
      · subst i
        simp [reflectSign, ← he, hi]
        ring
      · by_cases hj : j ∈ c.2 <;> simp [reflectSign, ← he, h, Ne.symm h, hj]
    · have hn (t : ZMod L) : face c i t ≠ a := fun hh => he (congrArg Prod.snd hh)
      simp [hn]
  · simp [coeff, hi]

def reflection (N d L : ℕ) [NeZero L] (j : Fin d) :
    SignedCells (torus (ZMod N) d L) where
  perm := reflectCell d L j
  sign _ i := reflectSign j (ZMod N) i.val.2
  sq _ i := by unfold reflectSign; split <;> simp
  inc _ a c := reflect_entry j (ZMod N) a.val c.val

end
end PolymerGas.Cubical
