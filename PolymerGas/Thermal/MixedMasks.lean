import PolymerGas.Thermal.RefinedLayers
import PolymerGas.Activity.Reconstruction

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Cluster Spacetime

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {p q : ℤ} (h : p+1+1+(q+1)+1 = D) (T : TimeBlocks M m) (r : ℕ)
    (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

def isMarked : Test N M D L p q → Prop :=
  Sum.elim (Witness (G) false r) (Witness (H) true r)

def smallMask : Labels T N D L p q → ℂ :=
  Sum.elim (keep (G) T false r) (keep (H) T true r)

omit [NeZero N] in
theorem mask_norm (x : Labels T N D L p q) : ‖smallMask T r x‖ ≤ 1 := by
  cases x
  · exact keep_norm _ _ _ _ _
  · exact keep_norm _ _ _ _ _

omit [NeZero N] in
theorem mask_weights :
    smallWeights (avoid (G) false r z) (avoid (H) true r v) T =
      change (smallWeights z v T) (smallMask T r) := by
  funext x
  cases x with
  | inl x => exact congrFun (keep_change (G) T false r z).symm x
  | inr y => exact congrFun (keep_change (H) T true r v).symm y

omit [NeZero m] in
theorem mask_amplitude (S : Finset (Test N M D L p q)) :
    amplitude h (avoid (G) false r z) (avoid (H) true r v) T S =
      if ∃ i ∈ S, isMarked r i then 0 else amplitude h z v T S := by
  by_cases hs : ∃ i ∈ S, isMarked r i
  · rw [if_pos hs,amplitude]
    split
    · unfold contribution
      rcases hs with ⟨x|y,hi,hw⟩
      · have hz : avoid (G) false r z x = 0 := if_pos hw
        rw [Finset.prod_eq_zero (Finset.mem_toLeft.mpr hi) hz,zero_mul,zero_mul]
      · have hv : avoid (H) true r v y = 0 := if_pos hw
        rw [Finset.prod_eq_zero (Finset.mem_toRight.mpr hi) hv,mul_zero,zero_mul]
    · rfl
  · have he : ∀ x ∈ S.toLeft, avoid (G) false r z x = z x :=
      fun x hx => if_neg (fun hw => hs ⟨.inl x,Finset.mem_toLeft.mp hx,hw⟩)
    have hm : ∀ y ∈ S.toRight, avoid (H) true r v y = v y :=
      fun y hy => if_neg (fun hw => hs ⟨.inr y,Finset.mem_toRight.mp hy,hw⟩)
    rw [if_neg hs,amplitude,amplitude,contribution,contribution,
      Finset.prod_congr rfl he,Finset.prod_congr rfl hm]

end
end PolymerGas.Thermal
