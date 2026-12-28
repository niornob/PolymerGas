import PolymerGas.Thermal.PinnedCycle
import PolymerGas.Gauge.Incidence

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L : ℕ} {X : Cellular (ZMod N)} {p : ℤ}

def incident (X : Cellular (ZMod N)) (p : ℤ) (S : Finset (X.cell p)) :
    Finset (X.cell (p+1)) :=
  Finset.univ.filter fun b => ∃ i ∈ S, X.bd p i b ≠ 0

theorem boundary_local {S : Finset (X.cell p)} {x y : X.Col (p+1)}
    (hx : ∀ b ∈ incident X p S, x b = y b) :
    ∀ i ∈ S, X.boundary p x i = X.boundary p y i := by
  intro i hi
  rw [Cellular.boundary_apply,Cellular.boundary_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases he : X.bd p i b = 0
  · rw [he,zero_mul,zero_mul]
  · rw [hx b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,he⟩)]

theorem incident_card [NeZero L] (B : Grid X D L) (hinj : Function.Injective (B.coord (p+1)))
    (S : Finset (X.cell p)) :
    (incident X p S).card ≤ S.card * (2 * ((D:ℤ)-p).toNat) := by
  have h : (incident X p S).image (B.coord (p+1)) ⊆
      S.biUnion (fun i => Gauge.cofaces (B.coord p i)) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨i,hi,(Gauge.mem_cofaces _ _).mpr (B.faces p i c he)⟩
  rw [← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card h).trans ?_
  apply Finset.card_biUnion_le_card_mul
  exact fun _ _ => Gauge.cofaces_card _

end
end PolymerGas.Thermal
