import PolymerGas.Thermal.FineLayers
import PolymerGas.Thermal.WitnessMass

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Duality
section
variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ} {β ε Jmin s : ℝ}
    (h : p+1+1+(q+1)+1 = D) (t u : ZMod M → ℝ)
    (J : (torus (ZMod N) D L).cell (p+1) → ℝ)
    (K : (torus (ZMod N) D L).cell (p+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell (p+1+1) → ZMod N → ℂ)

variable (hP : p+1+1 = (P : ℤ)) (hr : Extended N D P ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, ∑ j, ‖f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖g c j‖ ≤ s)

include hP hr hJ hK hf hg in
theorem extended_layers (ht : Durations m t β (duration ε Jmin))
    (hu : Durations m u β (duration ε Jmin)) :
    LayerBound (primalGrid (ZMod N) D L) (TimeBlocks.balanced M m ht.blocks) false p
      (rawElectricZ t u J f) (N*ε) ∧
    LayerBound (orientedGrid (ZMod N) D L) (TimeBlocks.balanced M m ht.blocks) true q
      (rawMagneticZ h t u K g P) (N*ε) := by
  have := hr.range
  constructor
  · exact fine_layers (primalGrid (ZMod N) D L) false (p := p) J
      (fun c i => electric (Vpar (t i) (f c)))
      (fun _ => Function.bijective_id) hr (by omega) ht hu hJ
      (fun c => (slice_weights ht hr.source hr.slice_small (P-1) (f c) (hf c)).1)
  · let C := (matching (dual (ZMod N) D L) D (p+1+1) (q+1+1) (by omega)).symm
    let A := (matching (dual (ZMod N) D L) D (p+1+1+1) (q+1) (by omega)).symm
    exact fine_layers (orientedGrid (ZMod N) D L) true (p := q) (fun a => K (A a))
      (fun c i => magnetic (Wperp (P-1) (u i) (g (C c))))
      (fun j => (gridCell (ZMod N) D L j).symm.bijective) hr (by omega) hu ht
      (fun a => hK (A a))
      (fun c => (slice_weights hu hr.source hr.slice_small (P-1) (g (C c)) (hg (C c))).2)


end

open Quantum Pressure

variable {N D L k q m n : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable {ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)
    (hm : m = ⌊β/duration ε Jmin⌋₊) (hn : m ≤ n+1)

include hr hJ hK hf hg hm hn in
theorem refined_layers :
    let T := TimeBlocks.balanced (n+2) m (by omega)
    LayerBound (G) T false k (refinedE u β n) (N*ε) ∧
    LayerBound (H) T true q (refinedM h u β n) (N*ε) := by
  obtain ⟨ht,hu⟩ := refined_durations hr.duration_pos hr.cold hm hn
  exact extended_layers h _ _ _ _ _ _ (by omega) hr hJ hK hf hg ht hu

end
end PolymerGas.Thermal
