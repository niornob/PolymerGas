import PolymerGas.Percolation.MoveCycle
import PolymerGas.Percolation.Axes
import PolymerGas.Percolation.Reflection

/-! The sign on a period is the orientation sign of its active axes.
For a reflected active coordinate we read the original period at minus one. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} {r : ℤ}
local notation "R" => ZMod N
local notation "V" => (Directions d r → R)

def reflectVector (j : Fin d) : V →ₗ[R] V where
  toFun v S := reflectSign j R S.val * v S
  map_add' v w := by funext S; simp [mul_add]
  map_smul' a v := by funext S; simp [mul_left_comm]

def permDir (σ : Equiv.Perm (Fin d)) (S : Directions d r) : Directions d r :=
  ⟨S.val.map σ.toEmbedding, by simpa using S.property⟩

theorem permDir_inverse (σ : Equiv.Perm (Fin d)) (S : Directions d r) :
    permDir σ.symm (permDir σ S) = S := by
  apply Subtype.ext
  ext i
  simp [permDir]

def permVector (σ : Equiv.Perm (Fin d)) : V →ₗ[R] V where
  toFun v S := axisSign R σ (permDir σ.symm S).val * v (permDir σ.symm S)
  map_add' v w := by funext S; simp [mul_add]
  map_smul' a v := by funext S; simp [mul_left_comm]

theorem permVector_at (σ : Equiv.Perm (Fin d)) (v : V) (S : Directions d r) :
    permVector σ v (permDir σ S) = axisSign R σ S.val * v S := by
  simp [permVector, permDir_inverse]

theorem reflect_probe (j : Fin d) (S : Finset (Fin d)) (c : Cube d L) :
    probe R S (fun _ => 0) (reflectCube j c) * reflectSign j R c.2 =
      reflectSign j R S * probe R S (fun k => if k.val = j then -1 else 0) c := by
  by_cases he : c.2 = S
  · subst S
    have h : Cubical.restrict c.2 (reflectCube j c).1 = (fun _ => 0) ↔
        Cubical.restrict c.2 c.1 = (fun k => if k.val = j then -1 else 0) := by
      rw [funext_iff, funext_iff]
      apply forall_congr'
      intro k
      by_cases hk : k.val = j
      · subst j
        simp [Cubical.restrict, reflectCube, k.property, sub_eq_zero, neg_eq_iff_eq_neg]
      · simp [Cubical.restrict, reflectCube, hk]
    unfold probe
    simp only [h, show (reflectCube j c).2 = c.2 from rfl]
    rw [mul_comm]
  · simp [probe, show (reflectCube j c).2 = c.2 from rfl, he]

theorem perm_probe (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) (c : Cube d L) :
    probe R (S.map σ.toEmbedding) (fun _ => 0) (permCube σ c) * axisSign R σ c.2 =
      axisSign R σ S * probe R S (fun _ => 0) c := by
  have h : Cubical.restrict (S.map σ.toEmbedding) (permCube σ c).1 = (fun _ => 0) ↔
      Cubical.restrict S c.1 = (fun _ => 0) := by
    constructor
    · intro ht
      funext i
      have hi := congrFun ht ⟨σ i.val,Finset.mem_map.mpr ⟨_,i.property,rfl⟩⟩
      simpa [Cubical.restrict, permCube] using hi
    · intro ht
      funext i
      obtain ⟨i,hi⟩ := i
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
      simpa [Cubical.restrict, permCube] using congrFun ht ⟨k,hk⟩
  unfold probe
  simp only [h, show (permCube σ c).2 = c.2.map σ.toEmbedding from rfl]
  by_cases he : c.2 = S
  · subst S
    rw [mul_comm]
    simp only [true_and, eq_self]
  · simp [he]

variable [NeZero L] [NeZero N] (p : ℕ)
local notation "T" => torus R d L
local notation "q" => ((p : ℤ)+1)

theorem read_reflection (j : Fin d) (z : ((T).presentation q).Cycle) :
    readCycle p ((reflection N d L j).moveCycle q z) = reflectVector j (readCycle p z) := by
  funext S
  exact read_move p _ z S S (fun k => if k.val = j then -1 else 0) (fun _ => 0)
    (reflectSign j R S.val) (fun i => reflect_probe j S.val i.val)

theorem read_permutation (σ : Equiv.Perm (Fin d)) (z : ((T).presentation q).Cycle) :
    readCycle p ((axisAction N d L σ).moveCycle q z) = permVector σ (readCycle p z) := by
  funext U
  obtain ⟨S,rfl⟩ : ∃ S, permDir σ S = U := ⟨permDir σ.symm U,permDir_inverse σ.symm U⟩
  rw [permVector_at]
  exact read_move p _ z S (permDir σ S) (fun _ => 0) (fun _ => 0)
    (axisSign R σ S.val) (fun i => perm_probe σ S.val i.val)

end
end PolymerGas.Gauge
