import PolymerGas.Duality.Resolution
import PolymerGas.Thermal.Grid
import PolymerGas.Thermal.ElectricTest

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (t : ℂ) (A : X.cell p → ZMod N → ℂ) (B : X.cell (p+1+1) → ZMod N → ℂ)

def ordinary (z : ℂ) : Slice X p where
  plaquette c := Wpar z (K c)
  link b := Wperp p t (g b)
  clock b := Vpar z (f b)
  star a := Vperp t (J a)

def insertion : Slice X p where
  plaquette c j := Wpar (t/2) (K c) j * B c j
  link _ := Wperp p 0 0
  clock b := Vpar (t/2) (f b)
  star a := eventCoeff (A a)

def measured (n : ℕ) := refineCircle (insertion X p K f t A B)
  (ordinary X p J K g f t (t/2)) (ordinary X p J K g f t t) n

def unmarked (n : ℕ) := measured X p J K g f t (fun _ _ => 1) (fun _ _ => 1) n

def magneticTest : Op N (X.cell (p+1)) :=
  diagonal (fun u => ∏ c, B c (X.d (p+1) u c))

def testOp := magneticTest X p B * electricTest X p A

def pick {ι : Type} (a : ι → ZMod N) := fun i j => if j = a i then (1:ℂ) else 0

theorem magnetic_single (b : X.Col (p+1+1)) :
    magneticTest X p (pick b) = Duality.magneticOutcome X p b := by
  rw [Duality.magnetic_diagonal,magneticTest]
  congr 1
  funext u
  by_cases h : X.d (p+1) u = b
  · simp [pick,h]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem test_outcome (a : X.Col p) (b : X.Col (p+1+1)) :
    testOp X p (pick a) (pick b) = Duality.syndrome X p a b := by
  rw [testOp,magnetic_single,Duality.syndrome]
  unfold pick
  rw [test_single]
  exact (Duality.outcomes_commute a b).symm.eq

theorem test_univ {Y : Cellular (ZMod N)} {s : ℕ} (P : Duality.SpatialPair X Y p s) :
    testOp X p (fun _ _ => 1) (fun _ _ => 1) = 1 := by
  simp [testOp,magneticTest,electricTest,P.electric_complete,Matrix.diagonal_one]

end
end PolymerGas.Thermal
