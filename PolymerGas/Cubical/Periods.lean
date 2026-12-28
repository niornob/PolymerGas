import PolymerGas.Cubical.Coordinates
import PolymerGas.Cubical.Evaluation

/-! Coordinate classes and their evaluation maps over a commutative ring. -/

namespace PolymerGas.Cubical
open Matrix
noncomputable section

variable {d L : ℕ} [NeZero L] {p : ℤ} (R : Type) [CommRing R]

abbrev homology (d L : ℕ) [NeZero L] (p : ℤ) := ((torus R d L).presentation p).H

def generator (S : Directions d (p+1)) (y : Vertex d L) : homology R d L p :=
  ((torus R d L).presentation p).proj ⟨sheet R S y, sheet_cycle R S y⟩

def period (S : Directions d (p+1)) (x : S.val → ZMod L) :
    homology R d L p →ₗ[R] R :=
  evaluate (torus R d L) p (fun c => probe R S.val x c.val) (by
    funext c
    rw [torus_d]
    exact probe_closed R S.val x c.val)

theorem period_generator (S T : Directions d (p+1)) (x : S.val → ZMod L) (y : Vertex d L) :
    period R S x (generator R T y) = if T = S then 1 else 0 := by
  unfold generator period
  rw [evaluate_proj]
  exact probe_sheet R S T x y

def periods (d L : ℕ) [NeZero L] (p : ℤ) :
    homology R d L p →ₗ[R] (Directions d (p+1) → R) :=
  LinearMap.pi fun S => period R S (fun _ => -1)

def realize (d L : ℕ) [NeZero L] (p : ℤ) :
    (Directions d (p+1) → R) →ₗ[R] homology R d L p :=
  ∑ S, (LinearMap.proj S : (Directions d (p+1) → R) →ₗ[R] R).smulRight
    (generator R S (0 : Vertex d L))

theorem period_realize (S : Directions d (p+1)) (x : S.val → ZMod L)
    (v : Directions d (p+1) → R) : period R S x (realize R d L p v) = v S := by
  simp [realize, LinearMap.sum_apply, map_sum, period_generator]

theorem periods_realize (d L : ℕ) [NeZero L] (p : ℤ) (v : Directions d (p+1) → R) :
    periods R d L p (realize R d L p v) = v := by
  funext S
  exact period_realize R S (fun _ => -1) v

theorem realize_injective (d L : ℕ) [NeZero L] (p : ℤ) :
    Function.Injective (realize R d L p) :=
  Function.LeftInverse.injective (g := periods R d L p) (periods_realize R d L p)

end
end PolymerGas.Cubical
