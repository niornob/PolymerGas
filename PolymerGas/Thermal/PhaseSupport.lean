import PolymerGas.Thermal.PieceTest
import PolymerGas.Thermal.Incident

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X D L) {p : ℤ}

/-- Candidate support of a reading. Include the original sites, and all
physical sites in checks consulted by the correction at any of these sites. -/
def readSupport (t : ℕ) (v : X.Col (p+1+1)) :=
  sites v ∪ incident X (p+1)
    (Finset.univ.filter fun i => ∃ b ∈ sites v, readRegion G t b i)

theorem local_response (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L)
    (v x y : X.Col (p+1+1)) (r : ZMod N)
    (he : ∀ i ∈ readSupport G t v, x i = y i) :
    x ⬝ᵥ v = y ⬝ᵥ v ∧
    repair G hp t hL (r • X.boundary (p+1) x) ⬝ᵥ v =
      repair G hp t hL (r • X.boundary (p+1) y) ⬝ᵥ v := by
  let S := Finset.univ.filter fun i => ∃ b ∈ sites v, readRegion G t b i
  have hh : ∀ i ∈ incident X (p+1) S, x i = y i := fun i hi =>
    he i (Finset.mem_union_right _ hi)
  constructor
  · apply Finset.sum_congr rfl
    intro b _
    by_cases hb : v b = 0
    · rw [hb,mul_zero,mul_zero]
    · rw [he b (Finset.mem_union_left _ ((mem_sites b).mpr hb))]
  · apply Finset.sum_congr rfl
    intro b _
    by_cases hb : v b = 0
    · rw [hb,mul_zero,mul_zero]
    · congr 1
      apply repair_local
      intro i hi
      have hi' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,(mem_sites b).mpr hb,hi⟩
      rw [Pi.smul_apply,Pi.smul_apply,boundary_local hh i hi']

end
end PolymerGas.Thermal
