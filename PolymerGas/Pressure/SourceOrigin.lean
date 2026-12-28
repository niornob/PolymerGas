import PolymerGas.Pressure.Sources

namespace PolymerGas.Pressure

theorem source_origin {N : ℕ} {I : Type} :
    shiftSource (0 : Sources N I) = 0 ∧ clockSource (0 : Sources N I) = 0 := by
  constructor <;> funext i j <;> simp [shiftSource, clockSource, readMode]

end PolymerGas.Pressure
