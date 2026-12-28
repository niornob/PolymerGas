import PolymerGas.Thermal.EventGas
import PolymerGas.Thermal.Avoid
import PolymerGas.Thermal.ComponentEvent

/-! The exact numerator is the difference of two full gases, with the
same boundary projection in both. This form keeps the original small label
type and allows a marked change estimate within each large family. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure

variable {N D L k q m : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (T : TimeBlocks (n+2) m) (r : ℕ)

variable (z : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1) (n+2) → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) ((q:ℤ)+1) (n+2) → ℂ)

theorem component_term (s : Full (G) T false k) (t : Full (H) T true q) :
    cutTest (componentEvent h r) (unpair h (Contact.assemble t).val)
        (Contact.assemble s).val * contribution h z v (roster s) (roster t) =
    contribution h z v (roster s) (roster t) -
    contribution h (avoid (G) false r z) (avoid (H) true r v) (roster s) (roster t) := by
  unfold cutTest contribution
  rw [avoid_product (G) T false r z s Function.injective_id (by omega),
    avoid_product (H) T true r v t (gridCell (ZMod N) D L _).symm.injective (by omega)]
  have he := cut_event h T r s t
  change _ ↔ Seen (G) T false r s ∨ Seen (H) T true r t at he
  rw [if_congr he rfl rfl]
  by_cases hs : Seen (G) T false r s <;> by_cases ht : Seen (H) T true r t <;> simp [hs,ht]

theorem total_sub {I : Type} {a b : Fintype I} {f g h : I → ℂ}
    (he : ∀ i, f i = g i - h i) :
    (∑ i ∈ @Finset.univ I a, f i) =
      (∑ i ∈ @Finset.univ I b, g i) - ∑ i ∈ @Finset.univ I b, h i := by
  rw [← Finset.sum_sub_distrib]
  exact total_congr he

theorem component_gas :
    eventGas h n T (componentEvent h r) z v =
      fullGas h z v T - fullGas h (avoid (G) false r z) (avoid (H) true r v) T := by
  unfold eventGas fullGas
  exact total_sub fun s => total_sub fun t => component_term h n T r z v s t

def componentRatio :=
  let Z := fullGas h (refinedE u β n) (refinedM h u β n) T
  let Z' := fullGas h (avoid (G) false r (refinedE u β n)) (avoid (H) true r (refinedM h u β n)) T
  (Z - Z') / Z

theorem component_ratio_eq :
    componentRatio h u β n T r =
      restrictedSum u β n (componentEvent h r) / restrictedSum u β n Set.univ := by
  rw [unrestricted_gas h u β n T, restricted_gas h u β n T, component_gas]
  rfl

end
end PolymerGas.Thermal
