import PolymerGas.Thermal.LayerLower

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open NormedSpace Pressure
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {A B C D : Matrix I I ℂ}

def symLayer (A B : Matrix I I ℂ) (t : ℝ) :=
  exp ((-(t/2)) • A) * exp ((-t) • B) * exp ((-(t/2)) • A)

theorem half_split (h : Commute A C) (t : ℝ) :
    exp ((-(t/2)) • (A-C)) * exp ((-(t/2)) • C) = exp ((-(t/2)) • A) := by
  have hc := (h.sub_left (Commute.refl C)).smul_left (-(t/2))
  rw [← Matrix.exp_add_of_commute _ _ (hc.smul_right (-(t/2))),← smul_add,sub_add_cancel]

theorem symLayer_lower [Nonempty I] (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : IsSelfAdjoint C) (hd : IsSelfAdjoint D)
    (hx : Commute B D) (hz : Commute A C) {t : ℝ} (ht : 0 ≤ t) :
    let V := exp ((-(t/2)) • (A-C))
    Real.exp (-(t*‖B-D‖)) • (V * symLayer C D t * Vᴴ) ≤ symLayer A B t := by
  let V := exp ((-(t/2)) • (A-C))
  let Z := exp ((-(t/2)) • C)
  let T := exp ((-t) • D)
  have hr : IsSelfAdjoint (-(t/2)) := by simp [IsSelfAdjoint]
  have he : Zᴴ = Z := (hr.smul hc).exp
  have hf : (exp ((-(t/2)) • A))ᴴ = exp ((-(t/2)) • A) := (hr.smul ha).exp
  have hg : V * (Z*T*Z) * Vᴴ = V*Z*T*(V*Z)ᴴ := by
    simp only [conjTranspose_mul,he,Matrix.mul_assoc]
  change Real.exp _ • (V * (Z*T*Z) * Vᴴ) ≤ _
  have hV : V * Z = exp ((-(t/2)) • A) := half_split hz t
  rw [hg,hV,hf,symLayer]
  have h := sandwich_mono (layer_lower hb hd hx ht) (exp ((-(t/2)) • A))
  rw [hf,mul_smul_comm,smul_mul_assoc] at h
  exact h

end
end PolymerGas.Thermal
