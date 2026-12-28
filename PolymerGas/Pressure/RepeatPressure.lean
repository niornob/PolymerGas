import PolymerGas.Pressure.PeriodicComplex
import PolymerGas.Pressure.VolumeBounds

namespace PolymerGas.Pressure
open Filter Topology Metric Quantum Cubical
open scoped Classical
noncomputable section

variable {N d p q : ℕ} [NeZero N] [NeZero q]
variable (J : Cell d q p → ℝ) (K : Cell d q ((p : ℤ)+1+1) → ℝ)

def repeatPressure (q : ℕ) [NeZero q]
    (F : ∀ L : ℕ, [NeZero L] → ℕ → CellSources N d p L → ℂ)
    (i : ℕ) (M : ℕ) (x : CellSources N d p q) :=
  if hi : i = 0 then 0 else
    letI : NeZero i := ⟨hi⟩
    F (q*i) M (pullSources (periodCell q) x)

def PeriodicConvergence (q : ℕ) [NeZero q] (m : ℕ) (R : ℝ)
    (F : ∀ L : ℕ, [NeZero L] → ℕ → CellSources N d p L → ℂ) : Prop :=
  ∃ Z W, ComplexLimits (repeatPressure q F)
    (fun i => infinitePressure (repeatPressure q F i)) W Z m R

theorem periodic_of_volumes {m r : ℕ} [NeZero m] {R C β : ℝ} (hd : p+1+(r+1) = d)
    (hb : 0 ≤ β) (hr : 0 ≤ R)
    (F : ∀ L : ℕ, [NeZero L] → ℕ → CellSources N d p L → ℂ)
    (h : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], VolumeBounds ((L:ℝ)^d) C R m
      (trotterFamily (torus (ZMod N) d L) p β (fun a => J (periodCell q a))
        (fun c => K (periodCell q c))) (F L)) :
    PeriodicConvergence q m R F := by
  apply periodic_complex_limits J K hd hb hr (C := C)
  have ht : Tendsto (fun i : ℕ => q*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (NeZero.pos q)) tendsto_id
  filter_upwards [ht.eventually h] with i hi
  intro _ M hm
  let T : CellSources N d p q →L[ℂ] CellSources N d p (q*i) := pullSources (periodCell q)
  have hs : Set.MapsTo T (closedBall 0 R) (closedBall 0 R) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (pull_norm _ x).trans hx
  have hp := hi M hm
  have he : repeatPressure q F i M = F (q*i) M ∘ T := by
    funext x
    rw [repeatPressure,dif_neg (NeZero.ne i)]
    rfl
  rw [he]
  refine ⟨hp.1.comp T.continuous.continuousOn hs,?_,fun x hx => hp.2.2 _ (hs hx)⟩
  rw [Function.comp_apply,map_zero]
  exact hp.2.1

end
end PolymerGas.Pressure
