import PolymerGas

open PolymerGas PolymerGas.Point
open scoped Classical
noncomputable section

#check PolymerGas.Point.Balanced
#check PolymerGas.Point.FacePowers
#check PolymerGas.Point.Propagates
#check PolymerGas.Point.SquareCountBound
#check PolymerGas.Point.SquareRegion
#check PolymerGas.Point.SquareRoot
#check PolymerGas.Point.bareLayers
#check PolymerGas.Point.cellMode
#check PolymerGas.Point.centerFactor
#check PolymerGas.Point.centerValue
#check PolymerGas.Point.centers
#check PolymerGas.Point.doubleFactor
#check PolymerGas.Point.doubleFixed
#check PolymerGas.Point.doubleGrouped
#check PolymerGas.Point.doubleWeightLocal
#check PolymerGas.Point.doubleWeightRaw
#check PolymerGas.Point.driftEdge
#check PolymerGas.Point.driftPhase
#check PolymerGas.Point.dualCenter
#check PolymerGas.Point.dualLink
#check PolymerGas.Point.faceAt
#check PolymerGas.Point.faceCharge
#check PolymerGas.Point.faceHistories
#check PolymerGas.Point.faceNeighbors
#check PolymerGas.Point.faceProduct
#check PolymerGas.Point.faceTerm
#check PolymerGas.Point.gridModes
#check PolymerGas.Point.gridPair
#check PolymerGas.Point.gridPull
#check PolymerGas.Point.magneticPressure
#check PolymerGas.Point.mirrorF
#check PolymerGas.Point.mirrorG
#check PolymerGas.Point.mirrorJ
#check PolymerGas.Point.mirrorK
#check PolymerGas.Point.originalCell
#check PolymerGas.Point.profileEquiv
#check PolymerGas.Point.profileFintype
#check PolymerGas.Point.squareCost
#check PolymerGas.Point.squareCount
#check PolymerGas.Point.squareGraph
#check PolymerGas.Point.squareLimit
#check PolymerGas.Point.squarePrefactor
#check PolymerGas.Point.squareRate
#check PolymerGas.Point.squareRootWeight
#check PolymerGas.Point.squareScale
#check PolymerGas.Point.squareSum
#check PolymerGas.Point.squareWeight
#check PolymerGas.Point.stateCount
#check PolymerGas.Point.unitMode
#check PolymerGas.Point.vertexSide

#check PolymerGas.Point.by_plaquette
#print PolymerGas.Point.by_plaquette
#print axioms PolymerGas.Point.by_plaquette

#check PolymerGas.Point.cell_mode_zero
#print PolymerGas.Point.cell_mode_zero
#print axioms PolymerGas.Point.cell_mode_zero

#check PolymerGas.Point.double_activity
#print PolymerGas.Point.double_activity
#print axioms PolymerGas.Point.double_activity

#check PolymerGas.Point.double_budget
#print PolymerGas.Point.double_budget
#print axioms PolymerGas.Point.double_budget

#check PolymerGas.Point.double_factor_ne
#print PolymerGas.Point.double_factor_ne
#print axioms PolymerGas.Point.double_factor_ne

#check PolymerGas.Point.double_fixed_norm
#print PolymerGas.Point.double_fixed_norm
#print axioms PolymerGas.Point.double_fixed_norm

#check PolymerGas.Point.double_grouped_trace
#print PolymerGas.Point.double_grouped_trace
#print axioms PolymerGas.Point.double_grouped_trace

#check PolymerGas.Point.double_ratio
#print PolymerGas.Point.double_ratio
#print axioms PolymerGas.Point.double_ratio

#check PolymerGas.Point.double_term
#print PolymerGas.Point.double_term
#print axioms PolymerGas.Point.double_term

#check PolymerGas.Point.double_trace
#print PolymerGas.Point.double_trace
#print axioms PolymerGas.Point.double_trace

#check PolymerGas.Point.drift_edge_local
#print PolymerGas.Point.drift_edge_local
#print axioms PolymerGas.Point.drift_edge_local

#check PolymerGas.Point.drift_edges
#print PolymerGas.Point.drift_edges
#print axioms PolymerGas.Point.drift_edges

#check PolymerGas.Point.drift_inactive
#print PolymerGas.Point.drift_inactive
#print axioms PolymerGas.Point.drift_inactive

#check PolymerGas.Point.drift_norm
#print PolymerGas.Point.drift_norm
#print axioms PolymerGas.Point.drift_norm

#check PolymerGas.Point.dual_endpoints
#print PolymerGas.Point.dual_endpoints
#print axioms PolymerGas.Point.dual_endpoints

#check PolymerGas.Point.dual_gradient
#print PolymerGas.Point.dual_gradient
#print axioms PolymerGas.Point.dual_gradient

#check PolymerGas.Point.eventually_magnetic_nonzero
#print PolymerGas.Point.eventually_magnetic_nonzero
#print axioms PolymerGas.Point.eventually_magnetic_nonzero

#check PolymerGas.Point.eventually_magnetic_pressure
#print PolymerGas.Point.eventually_magnetic_pressure
#print axioms PolymerGas.Point.eventually_magnetic_pressure

#check PolymerGas.Point.face_fourier
#print PolymerGas.Point.face_fourier
#print axioms PolymerGas.Point.face_fourier

#check PolymerGas.Point.face_fourier_time
#print PolymerGas.Point.face_fourier_time
#print axioms PolymerGas.Point.face_fourier_time

#check PolymerGas.Point.face_term_nonneg
#print PolymerGas.Point.face_term_nonneg
#print axioms PolymerGas.Point.face_term_nonneg

#check PolymerGas.Point.faces_bound
#print PolymerGas.Point.faces_bound
#print axioms PolymerGas.Point.faces_bound

#check PolymerGas.Point.grid_horizontal
#print PolymerGas.Point.grid_horizontal
#print axioms PolymerGas.Point.grid_horizontal

#check PolymerGas.Point.grid_modes_constant
#print PolymerGas.Point.grid_modes_constant
#print axioms PolymerGas.Point.grid_modes_constant

#check PolymerGas.Point.grid_modes_zero
#print PolymerGas.Point.grid_modes_zero
#print axioms PolymerGas.Point.grid_modes_zero

#check PolymerGas.Point.grid_trace
#print PolymerGas.Point.grid_trace
#print axioms PolymerGas.Point.grid_trace

#check PolymerGas.Point.grid_vertical
#print PolymerGas.Point.grid_vertical
#print axioms PolymerGas.Point.grid_vertical

#check PolymerGas.Point.inactive_gradients
#print PolymerGas.Point.inactive_gradients
#print axioms PolymerGas.Point.inactive_gradients

#check PolymerGas.Point.mirror_f_zero
#print PolymerGas.Point.mirror_f_zero
#print axioms PolymerGas.Point.mirror_f_zero

#check PolymerGas.Point.mirror_g_zero
#print PolymerGas.Point.mirror_g_zero
#print axioms PolymerGas.Point.mirror_g_zero

#check PolymerGas.Point.mirror_mass
#print PolymerGas.Point.mirror_mass
#print axioms PolymerGas.Point.mirror_mass

#check PolymerGas.Point.mirror_trace
#print PolymerGas.Point.mirror_trace
#print axioms PolymerGas.Point.mirror_trace

#check PolymerGas.Point.mode_mass
#print PolymerGas.Point.mode_mass
#print axioms PolymerGas.Point.mode_mass

#check PolymerGas.Point.normalized_double_trace
#print PolymerGas.Point.normalized_double_trace
#print axioms PolymerGas.Point.normalized_double_trace

#check PolymerGas.Point.paired_trace
#print PolymerGas.Point.paired_trace
#print axioms PolymerGas.Point.paired_trace

#check PolymerGas.Point.path_fourier
#print PolymerGas.Point.path_fourier
#print axioms PolymerGas.Point.path_fourier

#check PolymerGas.Point.profile_univ
#print PolymerGas.Point.profile_univ
#print axioms PolymerGas.Point.profile_univ

#check PolymerGas.Point.sign_mode_zero
#print PolymerGas.Point.sign_mode_zero
#print axioms PolymerGas.Point.sign_mode_zero

#check PolymerGas.Point.square_active_sum
#print PolymerGas.Point.square_active_sum
#print axioms PolymerGas.Point.square_active_sum

#check PolymerGas.Point.square_activity
#print PolymerGas.Point.square_activity
#print axioms PolymerGas.Point.square_activity

#check PolymerGas.Point.square_endpoints
#print PolymerGas.Point.square_endpoints
#print axioms PolymerGas.Point.square_endpoints

#check PolymerGas.Point.square_eventual_cost
#print PolymerGas.Point.square_eventual_cost
#print axioms PolymerGas.Point.square_eventual_cost

#check PolymerGas.Point.square_flat
#print PolymerGas.Point.square_flat
#print axioms PolymerGas.Point.square_flat

#check PolymerGas.Point.square_interval
#print PolymerGas.Point.square_interval
#print axioms PolymerGas.Point.square_interval

#check PolymerGas.Point.square_positive
#print PolymerGas.Point.square_positive
#print axioms PolymerGas.Point.square_positive

#check PolymerGas.Point.square_propagates
#print PolymerGas.Point.square_propagates
#print axioms PolymerGas.Point.square_propagates

#check PolymerGas.Point.square_same_side
#print PolymerGas.Point.square_same_side
#print axioms PolymerGas.Point.square_same_side

#check PolymerGas.Point.square_separate
#print PolymerGas.Point.square_separate
#print axioms PolymerGas.Point.square_separate

#check PolymerGas.Point.square_series
#print PolymerGas.Point.square_series
#print axioms PolymerGas.Point.square_series

#check PolymerGas.Point.square_source_bounds
#print PolymerGas.Point.square_source_bounds
#print axioms PolymerGas.Point.square_source_bounds

#check PolymerGas.Point.square_static
#print PolymerGas.Point.square_static
#print axioms PolymerGas.Point.square_static

#check PolymerGas.Point.square_static_sum
#print PolymerGas.Point.square_static_sum
#print axioms PolymerGas.Point.square_static_sum

#check PolymerGas.Point.square_tilt
#print PolymerGas.Point.square_tilt
#print axioms PolymerGas.Point.square_tilt

#check PolymerGas.Point.square_trace
#print PolymerGas.Point.square_trace
#print axioms PolymerGas.Point.square_trace

#check PolymerGas.Point.state_average
#print PolymerGas.Point.state_average
#print axioms PolymerGas.Point.state_average

#check PolymerGas.Point.state_constraint
#print PolymerGas.Point.state_constraint
#print axioms PolymerGas.Point.state_constraint

#check PolymerGas.Point.state_count_ne
#print PolymerGas.Point.state_count_ne
#print axioms PolymerGas.Point.state_count_ne

#check PolymerGas.Point.static_centers
#print PolymerGas.Point.static_centers
#print axioms PolymerGas.Point.static_centers

#check PolymerGas.Point.static_form
#print PolymerGas.Point.static_form
#print axioms PolymerGas.Point.static_form

#check PolymerGas.Point.static_square_card
#print PolymerGas.Point.static_square_card
#print axioms PolymerGas.Point.static_square_card

#check PolymerGas.Point.static_units
#print PolymerGas.Point.static_units
#print axioms PolymerGas.Point.static_units

#check PolymerGas.Point.sum_profiles
#print PolymerGas.Point.sum_profiles
#print axioms PolymerGas.Point.sum_profiles

#check PolymerGas.Point.unit_mode_zero
#print PolymerGas.Point.unit_mode_zero
#print axioms PolymerGas.Point.unit_mode_zero

#check PolymerGas.Point.unit_modes
#print PolymerGas.Point.unit_modes
#print axioms PolymerGas.Point.unit_modes

#check PolymerGas.Point.unit_parallel
#print PolymerGas.Point.unit_parallel
#print axioms PolymerGas.Point.unit_parallel

#check PolymerGas.Point.unit_transverse
#print PolymerGas.Point.unit_transverse
#print axioms PolymerGas.Point.unit_transverse

open Quantum Duality Cubical Filter Matrix

-- Local signs can give the two sources different mode permutations.
example : signIndex 0 5 1 = 4 ∧ signIndex 1 5 1 = 1 := by decide
example : signIndex 0 5 (-1) = 1 ∧ signIndex 1 5 (-1) = 4 := by decide
example : ((8+7+6+5) + (1+2+3+4) : ℕ) = 36 ∧
    ((5+6+7+8) + (4+3+2+1) : ℕ) = 36 := by decide

-- A self-inverse unit need not be ±1 at composite N.
example : (3 : ZMod 8) * 3 = 1 := by decide
example : unitMode (3 : ZMod 8) (by decide) 2 = 6 ∧
    unitMode (3 : ZMod 8) (by decide) 4 = 4 := by decide

example (τ j : ℂ) (x : ZMod 8) :
    Wpar τ j (3*x) = Wpar τ j x ∧ Vperp τ j (3*x) = Vperp τ j x :=
  static_units 3 (by decide) τ j x

example (p : ℕ) (τ : ℂ) (g : ZMod 8 → ℂ) (x : ZMod 8) :
    Wperp p τ (g ∘ unitMode 3 (by decide)) (3*x) = Wperp p τ g x :=
  unit_transverse 3 (by decide) p τ g x

example (g : ZMod 1 → ℂ) :
    (∑ j ∈ Finset.univ.erase (0 : ZMod 1), ‖g ((Equiv.refl _) j)‖) =
    ∑ j ∈ Finset.univ.erase (0 : ZMod 1), ‖g j‖ :=
  mode_mass (Equiv.refl _) rfl g

-- Trace exchange also holds with a single time step.
example {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (τ : ℂ) (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g f : X.cell (p+1) → ZMod N → ℂ) :
    Matrix.trace (transfer X p τ J K g f) =
    Matrix.trace (transfer Y s τ (P.dualJ K) (P.dualK J) (P.dualG f) (P.dualH g)) := by
  simpa only [pow_one] using paired_trace P 1 τ J K g f

example {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) :
    (∑ z : X.Col ((0:ℤ)+1), ZMod.stdAddChar (z ⬝ᵥ (0 : X.Col ((0:ℤ)+1)))) =
    stateCount X := (state_average X 0).trans (if_pos rfl)

example (X : Cellular (ZMod 4)) (m : X.Col ((0:ℤ)+1+1))
    (ν : X.Col ((0:ℤ)+1)) (h : ν ≠ X.boundary (0+1) m) :
    (∑ z : X.Col ((0:ℤ)+1), ZMod.stdAddChar (-(X.d (0+1) z ⬝ᵥ m)) *
      ZMod.stdAddChar (z ⬝ᵥ ν)) = 0 := (state_constraint X m ν).trans (if_neg h)

example (X : Cellular (ZMod 4)) (u : ZMod 1 → Layer X) (v : FacePowers X 1)
    (b : X.cell ((0:ℤ)+1)) (h : b ∉ active X u) :
    driftEdge X u v b = 1 := drift_inactive X u v b h

example (X : Cellular (ZMod 4)) (u : ZMod 1 → Layer X) (v : FacePowers X 1) :
    ‖driftPhase X u v‖ = 1 := drift_norm X u v

example (N L : ℕ) [NeZero L] (b : Link 2 L) :
    (dualLink N L).symm (dualLink N L b) = b := (dualLink N L).symm_apply_apply _

example (a : Vtx 2 1) (c : Tile 2 1) :
    ¬ (squareGraph 1).meet (.inl a) (.inr (.inr c)) := square_separate a c

example (z : Profile 4 2 2) (r : TorusSite 2 2) (h : SquareRoot r z) (he : z.links = ∅) :
    centers z = 4 := static_centers h he

example (r : TorusSite 2 1) (S : Finset (Profile 4 2 1)) (h : ∀ z ∈ S, SquareRoot r z)
    (he : ∀ z ∈ S, z.links = ∅) : S.card ≤ 3 := static_square_card S h he

example {N Δ : ℕ} [NeZero N] {q u : ℝ} (h : SquareRegion N Δ q u) :
    squareRate N Δ q u < 1 := (square_source_bounds h).1

example (β B : ℝ) (hb : 0 < β) (hB : 0 < B) (Δ : ℕ) (hd : 0 < Δ) :
    SquareRegion 4 Δ (ratio 4 β B) 0 := by
  obtain ⟨ε,hε,ha⟩ := square_interval 4 hd hb hB
  simpa using ha 0 le_rfl hε

-- Specialize the magnetic endpoint to dimension three and one time step.
example {N : ℕ} [NeZero N] {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree 3) 3 (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) 3 L).cell (1:ℕ) → ℝ)
    (K : (torus (ZMod N) 3 L).cell ((1:ℤ)+1+1) → ℝ)
    (g f : (torus (ZMod N) 3 L).cell ((1:ℤ)+1) → ZMod N → ℂ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Matrix.trace (transfer (torus (ZMod N) 3 L) 1 (↑β) (fun a => J a)
      (fun c => K c) g f) ≠ 0 := by
  filter_upwards [eventually_magnetic_nonzero (p := 1) rfl hb ha hB hs₀ h] with L hc
  intro _ J K g f hk hkb hj hg hf hs
  simpa only [Nat.cast_one,div_one,pow_one] using hc 1 J K g f hk hkb hj hg hf hs

end
