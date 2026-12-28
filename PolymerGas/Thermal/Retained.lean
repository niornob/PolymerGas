import PolymerGas.Thermal.OutsideAlgebra

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] (e : I ≃ A × B)

def Retained (M : Matrix I I ℂ) : Prop := ∃ T, outsideHom e T = M

theorem retained_zero : Retained e 0 := ⟨0,map_zero _⟩
theorem retained_one : Retained e 1 := ⟨1,map_one _⟩

variable {e} {M R : Matrix I I ℂ}

theorem retained_sub (h : Retained e M) (g : Retained e R) : Retained e (M-R) := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨S,rfl⟩ := g
  exact ⟨_,map_sub _ T S⟩

theorem retained_neg (h : Retained e M) : Retained e (-M) := by
  obtain ⟨T,rfl⟩ := h
  exact ⟨_,map_neg _ T⟩

theorem retained_mul (h : Retained e M) (g : Retained e R) : Retained e (M*R) := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨S,rfl⟩ := g
  exact ⟨_,map_mul _ T S⟩

theorem retained_pow (h : Retained e M) (n : ℕ) : Retained e (M^n) := by
  obtain ⟨T,rfl⟩ := h
  exact ⟨_,map_pow _ T n⟩

theorem retained_smul (z : ℂ) (h : Retained e M) : Retained e (z • M) := by
  obtain ⟨T,rfl⟩ := h
  exact ⟨_,outsideHom_smul e z T⟩

theorem retained_sum {J : Type} [Fintype J] {f : J → Matrix I I ℂ}
    (h : ∀ j, Retained e (f j)) : Retained e (∑ j, f j) := by
  choose T ht using h
  exact ⟨∑ j, T j,by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => ht j⟩

theorem retained_exp (h : Retained e M) : Retained e (exp M) := by
  obtain ⟨T,rfl⟩ := h
  exact ⟨_,outsideHom_exp e T⟩

end
end PolymerGas.Thermal
