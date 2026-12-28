import PolymerGas.Thermal.LowerIncident
import PolymerGas.Thermal.ConstantModes

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Pressure
variable {N p : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (u : HermitianData X p) (U : Finset (X.cell (p+1)))

/-- Delete every check acting on U and every nonscalar source at U. -/
def clearRegion : HermitianData X p where
  J a := if a ∈ lowerIncident X p U then 0 else u.J a
  K c := if c ∈ incident X (p+1) U then 0 else u.K c
  g := retainMode U u.g
  f := retainMode U u.f
  realJ a := by split <;> simp [u.realJ]
  realK c := by split <;> simp [u.realK]
  shift := retain_symm U u.g u.shift
  clock := retain_symm U u.f u.clock

theorem clear_edit {C s : ℝ} (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase 0, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) :
    editCost u (clearRegion u U) ≤
      ((lowerIncident X p U).card + ((incident X (p+1) U).card:ℝ)) * C + U.card * s := by
  unfold editCost changeCost
  rw [add_add_add_comm,add_mul,add_comm (((lowerIncident X p U).card:ℝ)*C)]
  exact add_le_add (add_le_add (masked_sum _ _ hk) (masked_sum _ _ hj))
    (source_edit U u.f u.g hs)

omit [NeZero N] in
theorem clear_star {a : X.cell p} (ha : (clearRegion u U).J a ≠ 0) :
    ∀ b ∈ U, X.bd p a b = 0 := by
  intro b hb
  by_contra h
  have hi : a ∈ lowerIncident X p U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb,h⟩
  exact ha (if_pos hi)

omit [NeZero N] in
theorem clear_plaquette {c : X.cell (p+1+1)} (hc : (clearRegion u U).K c ≠ 0) :
    ∀ b ∈ U, X.bd (p+1) b c = 0 := by
  intro b hb
  by_contra h
  have hi : c ∈ incident X (p+1) U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb,h⟩
  exact hc (if_pos hi)

end
end PolymerGas.Thermal
