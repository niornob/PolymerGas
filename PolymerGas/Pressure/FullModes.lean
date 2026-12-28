import PolymerGas.Pressure.Sources

namespace PolymerGas.Pressure

theorem full_modes {N : ℕ} [NeZero N] {I : Type} (x : Sources N I) (i : I) :
    (∑ j, (‖shiftSource x i j‖ + ‖clockSource x i j‖)) = ‖x i‖ := by
  calc
    (∑ j, (‖shiftSource x i j‖ + ‖clockSource x i j‖)) =
        ∑ j ∈ Finset.univ.erase (0 : ZMod N),
          (‖shiftSource x i j‖ + ‖clockSource x i j‖) := by
      rw [← Finset.sum_erase_add _
        (fun j => ‖shiftSource x i j‖ + ‖clockSource x i j‖)
        (Finset.mem_univ (0 : ZMod N))]
      simp [shiftSource, clockSource, readMode]
    _ = ‖x i‖ := (site_norm x i).symm

end PolymerGas.Pressure
