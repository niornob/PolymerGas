import PolymerGas.Cubical.Cells
import PolymerGas.Cubical.Signs
import PolymerGas.Cubical.Cancel

/-! The two faces in an active direction are taken with multiplicity.
The alternating signs anticommute while the translations commute. -/

namespace PolymerGas.Cubical
open Matrix

variable {d L : ℕ} {R : Type} [CommRing R]

def diff (f : Cube d L → R) (c : Cube d L) : R :=
  ∑ i, coeff R c.2 i * (f (face c i 1) - f (face c i 0))

private def mixed (f : Cube d L → R) (c : Cube d L) (i j : Fin d) : R :=
  (f (face (face c i 1) j 1) - f (face (face c i 1) j 0)) -
  (f (face (face c i 0) j 1) - f (face (face c i 0) j 0))

private theorem mixed_comm (f : Cube d L → R) (c : Cube d L) (i j : Fin d) :
    mixed f c i j = mixed f c j i := by
  unfold mixed
  rw [face_comm c i j 1 1, face_comm c i j 1 0, face_comm c i j 0 1, face_comm c i j 0 0]
  exact sub_sub_sub_comm _ _ _ _

theorem diff_sq (f : Cube d L → R) (c : Cube d L) : diff (diff f) c = 0 := by
  let term (i j : Fin d) := coeff R c.2 i * coeff R (c.2.erase i) j * mixed f c i j
  have he : diff (diff f) c = ∑ i, ∑ j, term i j := by
    unfold diff
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ * (coeff R (c.2.erase i) j * _ - coeff R (c.2.erase i) j * _) = _
    rw [← mul_sub, ← mul_assoc]
    rfl
  rw [he]
  apply sum_skew
  · intro i
    simp [term, coeff]
  · intro i j
    unfold term
    rw [coeff_swap, mixed_comm f c i j, neg_mul]

variable (R : Type) [CommRing R]

def entry (a c : Cube d L) : R := diff (fun b => if b = a then 1 else 0) c

theorem period_one (a c : Cube d 1) : entry R a c = 0 := by
  simp [entry, diff, face_period_one]

variable [NeZero L]

/-- Evaluation on a column only inspects faces of the preceding degree. -/
theorem sum_faces (p : ℤ) (c : Cell d L (p+1)) (f : Cube d L → R) :
    ∑ a : Cell d L p, entry R a.val c.val * f a.val = diff f c.val := by
  have eval (i : Fin d) (hi : i ∈ c.val.2) (t : ZMod L) :
      ∑ a : Cell d L p, (if face c.val i t = a.val then (1 : R) else 0) * f a.val =
        f (face c.val i t) := by
    let b : Cell d L p := ⟨_, face_degree c i hi t⟩
    change ∑ a : Cell d L p, (if b.val = a.val then (1 : R) else 0) * f a.val = f b.val
    simp [Subtype.val_inj]
  unfold entry diff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ c.val.2
  · simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, eval i hi]
  · simp [coeff, hi]

def matrix (d L : ℕ) [NeZero L] (p : ℤ) : Matrix (Cell d L p) (Cell d L (p+1)) R :=
  Matrix.of fun a c => entry R a.val c.val

theorem square (d L : ℕ) [NeZero L] (p : ℤ) :
    matrix R d L p * matrix R d L (p+1) = 0 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [matrix, Matrix.of_apply, mul_comm (entry R a.val _)]
  rw [sum_faces R (p+1) c (entry R a.val)]
  exact diff_sq _ _

def torus (d L : ℕ) [NeZero L] : Cellular R where
  cell := Cell d L
  bd := matrix R d L
  square := square R d L

theorem torus_d (p : ℤ) (f : Cube d L → R) (c : Cell d L (p+1)) :
    (torus R d L).d p (fun a => f a.val) c = diff f c.val :=
  sum_faces R p c f

end PolymerGas.Cubical
