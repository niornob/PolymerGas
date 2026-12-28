import PolymerGas.Gauge.Adaptive
import PolymerGas.Gauge.FiniteWilson

/-! Proposition 6.3. The pairing condition is independent of the chosen
representative of the product twist. The lists and the nonzero classes
are fixed for each side length before the two random variables are read. -/
namespace PolymerGas.Gauge
open Cubical Matrix Filter Topology
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (p : ℕ)

theorem pairing_coset (X : Cellular (ZMod N)) (ξ ζ : X.Col (p+1+1))
    (hξ : X.d (p+1+1) ξ = 0) (hζ : X.d (p+1+1) ζ = 0)
    (h : ξ - ζ ∈ LinearMap.range (X.d (p+1))) :
    pairing X p ξ hξ = pairing X p ζ hζ := by
  obtain ⟨w,hw⟩ := h
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (X.presentation (p+1)).proj_surj v
  rw [pairing_proj,pairing_proj,← sub_eq_zero,← dotProduct_sub,← hw,
    dotProduct_comm,X.stokes,show X.boundary (p+1) z.val = 0 from z.property,dotProduct_zero]

variable (α : ∀ n, SliceClass N p n) (ha : ∀ n, α n ≠ 0)
    (o : ∀ n, Listing (PairOf p (α n))) (β k : ℝ)

def twoSlabLimits (r : ℝ) : Prop :=
  Tendsto (fun n => event (prcm (β*k) (middle N p n) p)
    (slabEvent p (halfway n) (α n))) atTop (𝓝 r) ∧
  Tendsto (fun n => relativeMean p (halfway n) (α n) (o n) (β*k)) atTop (𝓝 (r : ℂ))

theorem limits_of_real (r : ℝ)
    (h : Tendsto (success p α (β*k)) atTop (𝓝 r) ∧
      Tendsto (correlation p α o (β*k)) atTop (𝓝 r)) :
    twoSlabLimits p α o β k r := by
  constructor
  · have he (n : ℕ) : event (prcm (β*k) (middle N p n) p)
        (slabEvent p (halfway n) (α n)) = success p α (β*k) n :=
      slab_prcm p _ _ _
    simp_rw [he]
    exact h.1
  · simp_rw [relative_mean]
    exact (Complex.continuous_ofReal.tendsto r).comp h.2

include ha in
theorem toric_gauge_consequences (ds : MiddleInput N p) (ho : Odd N)
    (hβ : 0 < β) (hk : 0 < k) :
    (∀ n (y : OpenSet (middle N p n) p),
      (slabEvent p (halfway n) (α n) y ↔ projected p (α n) y) ∧
      conditionalMean (middle N p n) p y (embedSlice p (0 : ZMod (n+3))
        (chosen p (halfway n) (α n) (o n) y).1.val.val) = 0 ∧
      conditionalMean (middle N p n) p y (embedSlice p (halfway n)
        (chosen p (halfway n) (α n) (o n) y).2.val.val) = 0) ∧
    (β*k < threshold N → twoSlabLimits p α o β k 0) ∧
    (threshold N < β*k → twoSlabLimits p α o β k 1) ∧
    (∀ n (η : (sliceTorus N p n).Col (p+1)) (hη : (sliceTorus N p n).d (p+1) η = 0)
      (ξ : (torus (ZMod N) (2*(p+1)+1+1) (n+3)).Col (p+1+1)),
      ξ - productFlux p η ∈ LinearMap.range
        ((torus (ZMod N) (2*(p+1)+1+1) (n+3)).d (p+1)) →
      1 - Real.exp (-β * cost (middle N p n) p β k ξ) =
        event (prcm (β*k) (middle N p n) p) (fun y =>
          ∃ a, evaluate (sliceTorus N p n) p η hη a ≠ 0 ∧ slabEvent p (halfway n) a y)) := by
  refine ⟨fun n y => ⟨slab_iff p _ (halfway_ne n) _ y,
    single_loop_zero p _ _ (o n) y (ha n)⟩, ?_, ?_, ?_⟩
  · exact fun h => limits_of_real p α o β k 0 (adaptive_below p α ha o ds ho β k hβ hk h)
  · exact fun h => limits_of_real p α o β k 1 (adaptive_above p α ha o ds ho β k hβ hk h)
  · intro n η hη ξ he
    have hc : (torus (ZMod N) (2*(p+1)+1+1) (n+3)).d (p+1+1) ξ = 0 := by
      obtain ⟨w,hw⟩ := he
      rw [eq_add_of_sub_eq hw.symm,map_add,Cellular.d_d,zero_add]
      exact flux_closed p η hη
    exact product_twist p β k _ (halfway_ne n) hβ η hη ξ hc
      (pairing_coset p (middle N p n) _ _ _ _ he)

end
end PolymerGas.Gauge
