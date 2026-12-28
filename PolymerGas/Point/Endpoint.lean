import PolymerGas.Point.Support
import PolymerGas.Point.Absorb
import PolymerGas.Point.Fan

/-! Both inequalities of eq:endpoint-activity on a periodic cubic lattice, uniformly in the mesh. -/

namespace PolymerGas.Point
open Cubical
open scoped Classical
noncomputable section

theorem endpoint_activity {N D L : ℕ} [NeZero N] [NeZero L] (β : ℝ)
    (J : (torus (ZMod N) D L).cell (0:ℤ) → ℝ) (K : (torus (ZMod N) D L).cell ((0:ℤ)+1+1) → ℝ)
    (g f : (torus (ZMod N) D L).cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : (torus (ZMod N) D L).Col 0) (E : Finset ((torus (ZMod N) D L).cell ((0:ℤ)+1)))
    (σ : (torus (ZMod N) D L).Col ((0:ℤ)+1+1))
    (M : ℕ) [NeZero M] {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s) :
    let q := ratio N β B
    let u := Real.exp (β*s) - 1
    let x := Real.exp (-β*A)
    let v := (occupied l).card
    let k := E.card
    let r := (occupied σ).card
    let c := 2 * (D - 1)
    (∑ p, ‖grouped (torus (ZMod N) D L) β J K g f l E σ M p‖) ≤ q^v * u^k * x^(r-c*k) ∧
      q^v * u^k * x^(r-c*k) ≤ q^v * (u * (x^c)⁻¹)^k * x^r := by
  dsimp only
  refine ⟨support_bound (torus (ZMod N) D L) β J K g f l E σ M hb ha hB hj hjb hk hg hf hs (C := 2 * (D - 1))
    (torus_fan (N := N) (D := D) (L := L)), ?_⟩
  exact absorb_faces (ratio_range (N := N) hb hB).1 (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb hs₀)))
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha))
    _ _ _ _

end
end PolymerGas.Point
