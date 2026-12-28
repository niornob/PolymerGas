import PolymerGas.Thermal.GoodCode
import PolymerGas.Thermal.PhaseSupport

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)

theorem shift_reading_local (u x y : (X).Col (((k+1:ℕ):ℤ)+1))
    (he : ∀ i ∈ readSupport (G) (p := k) t u, x i = y i) :
    u ⬝ᵥ x = u ⬝ᵥ y ∧
    u ⬝ᵥ primalRepair t hL (starLabel (X) (k+1) x) =
      u ⬝ᵥ primalRepair t hL (starLabel (X) (k+1) y) := by
  have hw := local_response (G) (p := k) (by positivity) t hL u x y
    ((-1 : ZMod N)^(k+1+1)) he
  simp only [primalRepair,dotProduct_comm u,smul_dotProduct]
  exact ⟨hw.1,congrArg (fun z : ZMod N => (-1 : ZMod N)^(k+1+1) • z) hw.2⟩

omit [NeZero N] [NeZero L] in
theorem dot_relabel {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (u v : I → ZMod N) : (u ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = u ⬝ᵥ v := by
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem clock_reading_local (v x y : (X).Col (((k+1:ℕ):ℤ)+1))
    (he : ∀ i ∈ readSupport (H) (p := q) t (v ∘ (P).middle.symm),
      x ((P).middle.symm i) = y ((P).middle.symm i)) :
    x ⬝ᵥ v = y ⬝ᵥ v ∧
    dualRepair h t hL ((X).d (((k+1:ℕ):ℤ)+1) x) ⬝ᵥ v =
      dualRepair h t hL ((X).d (((k+1:ℕ):ℤ)+1) y) ⬝ᵥ v := by
  have hw := local_response (H) (p := q) (by positivity) t hL (v ∘ (P).middle.symm)
    (x ∘ (P).middle.symm) (y ∘ (P).middle.symm) 1 he
  rw [one_smul,one_smul] at hw
  refine ⟨(dot_relabel (P).middle x v).symm.trans
    (hw.1.trans (dot_relabel (P).middle y v)),?_⟩
  conv_lhs => rw [← dot_relabel (P).middle]
  conv_rhs => rw [← dot_relabel (P).middle]
  have hm (z : (X).Col (((k+1:ℕ):ℤ)+1)) :
      dualRead h ((X).d (((k+1:ℕ):ℤ)+1) z) =
        (Y).boundary ((q:ℤ)+1) (z ∘ (P).middle.symm) :=
    (dualRead_pair h _).trans (dual_label (P) z)
  simp only [dualRepair,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  rw [hm x,hm y]
  exact hw.2

end
end PolymerGas.Thermal
