import PolymerGas.Thermal.MarkedGrid
import PolymerGas.Thermal.Symmetric

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (t : ℂ) (A : X.cell p → ZMod N → ℂ) (B : X.cell (p+1+1) → ZMod N → ℂ)

theorem ordinary_op (z : ℂ) :
    (ordinary X p J K g f t z).op =
    NormedSpace.exp ((-z) • Hz X p K f) * fullX X p J g t := by
  ext s u
  rw [Hz_kernel,Matrix.diagonal_mul,fullX,Hx_kernel,Finset.mul_sum]
  rfl

theorem insertion_op :
    (insertion X p K f t A B).op = halfZ X p K f t * testOp X p A B := by
  ext s u
  rw [halfZ,Hz_kernel,Matrix.diagonal_mul,testOp,magneticTest,
    Matrix.diagonal_mul,test_kernel,Finset.mul_sum,Finset.mul_sum,Slice.op]
  apply Finset.sum_congr rfl
  intro n _
  simp only [insertion,Slice.weight,Finset.prod_mul_distrib,horizontal,show (0 : ZMod N → ℂ) = (fun _ => 0) by rfl]
  ring

theorem measured_trace (n : ℕ) :
    gridZ (measured X p J K g f t A B n) =
      trace (testOp X p A B * symStep X p J K g f t ^ (n+1)) := by
  rw [measured,grid_trace,insertion_op,ordinary_op,ordinary_op,marked_trace]
  unfold transfer halfZ fullX
  simp only [mul_assoc]

theorem unmarked_trace {Y : Cellular (ZMod N)} {s : ℕ}
    (P : Duality.SpatialPair X Y p s) (n : ℕ) :
    gridZ (unmarked X p J K g f t n) = trace (transfer X p t J K g f ^ (n+1)) := by
  rw [unmarked,measured_trace,test_univ X p P,one_mul,sym_trace]

end
end PolymerGas.Thermal
