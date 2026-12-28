import PolymerGas.Percolation.AxisSign
import PolymerGas.Percolation.SignedCells
import PolymerGas.Percolation.Translate
import Mathlib.Logic.Equiv.Fintype

/-! Signed coordinate permutations and translations act transitively on
plaquettes of any fixed degree. -/
namespace PolymerGas.Cubical
open Gauge
noncomputable section
variable {d L : ℕ} (σ : Equiv.Perm (Fin d))

def permCube (c : Cube d L) : Cube d L :=
  (fun i => c.1 (σ.symm i), c.2.map σ.toEmbedding)

theorem permCube_cancel (c : Cube d L) : permCube σ.symm (permCube σ c) = c := by
  apply Prod.ext
  · funext i
    simp [permCube]
  · ext i
    simp [permCube]

def permCell (d L : ℕ) (σ : Equiv.Perm (Fin d)) (q : ℤ) : Equiv.Perm (Cell d L q) where
  toFun c := ⟨permCube σ c.val, by simpa [permCube] using c.property⟩
  invFun c := ⟨permCube σ.symm c.val, by simpa [permCube] using c.property⟩
  left_inv c := Subtype.ext (permCube_cancel σ c.val)
  right_inv c := Subtype.ext (permCube_cancel σ.symm c.val)

theorem perm_face (c : Cube d L) (i : Fin d) (t : ZMod L) :
    face (permCube σ c) (σ i) t = permCube σ (face c i t) := by
  apply Prod.ext
  · funext j
    obtain ⟨j,rfl⟩ := σ.surjective j
    simp [face, permCube, Pi.single_apply]
  · exact (Finset.map_erase σ.toEmbedding c.2 i).symm

theorem perm_entry (R : Type) [CommRing R] (a c : Cube d L) :
    entry R (permCube σ a) (permCube σ c) =
      axisSign R σ a.2 * axisSign R σ c.2 * entry R a c := by
  have hinj : Function.Injective (permCube σ : Cube d L → Cube d L) :=
    Function.LeftInverse.injective (permCube_cancel σ)
  unfold entry diff
  rw [← Equiv.sum_comp σ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [perm_face, perm_face]
  simp only [hinj.eq_iff]
  change coeff R (c.2.map σ.toEmbedding) (σ i) * _ = _
  by_cases hi : i ∈ c.2
  · rw [coeff_permute R σ _ _ hi]
    by_cases he : c.2.erase i = a.2
    · rw [he, mul_assoc]
    · have hn (t : ZMod L) : face c i t ≠ a := fun hh => he (congrArg Prod.snd hh)
      simp [hn]
  · simp [coeff, hi]

def axisAction (N d L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin d)) :
    SignedCells (torus (ZMod N) d L) where
  perm := permCell d L σ
  sign _ i := axisSign (ZMod N) σ i.val.2
  sq _ _ := axisSign_sq _ _ _
  inc _ a c := perm_entry σ (ZMod N) a.val c.val

def translation (N d L : ℕ) [NeZero L] (v : Vertex d L) :
    SignedCells (torus (ZMod N) d L) where
  perm := shiftCell v
  sign _ _ := 1
  sq _ _ := one_mul _
  inc q a c := by
    rw [one_mul, one_mul]
    exact shiftCell_entry _ v q a c

theorem match_axes (S T : Finset (Fin d)) (h : S.card = T.card) :
    ∃ e : Equiv.Perm (Fin d), S.map e.toEmbedding = T := by
  let e : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact e.extendSubtype_mem i hi

theorem cell_transitive (N : ℕ) [NeZero L] {q : ℤ} (a c : Cell d L q) :
    ∃ (e : Equiv.Perm (Fin d)) (v : Vertex d L),
      (translation N d L v).perm q ((axisAction N d L e).perm q a) = c := by
  obtain ⟨e,he⟩ := match_axes a.val.2 c.val.2 (Int.ofNat_inj.mp (a.property.trans c.property.symm))
  refine ⟨e,c.val.1 - (permCube e a.val).1,Subtype.ext (Prod.ext ?_ he)⟩
  change (permCube e a.val).1 + (c.val.1 - (permCube e a.val).1) = c.val.1
  exact add_sub_cancel _ _

end
end PolymerGas.Cubical
