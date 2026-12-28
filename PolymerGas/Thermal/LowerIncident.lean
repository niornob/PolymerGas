import PolymerGas.Thermal.Incident

namespace PolymerGas.Thermal
open Cubical
open scoped Classical
noncomputable section

def lowerIncident {N : ℕ} (X : Cellular (ZMod N)) (p : ℤ)
    (U : Finset (X.cell (p+1))) : Finset (X.cell p) :=
  Finset.univ.filter fun i => ∃ b ∈ U, X.bd p i b ≠ 0

theorem lowerIncident_card {N D L : ℕ} [NeZero L] {X : Cellular (ZMod N)} {p : ℤ}
    (B : Grid X D L) (hinj : Function.Injective (B.coord p))
    (U : Finset (X.cell (p+1))) :
    (lowerIncident X p U).card ≤ U.card * (2 * (p+1).toNat) := by
  have h : (lowerIncident X p U).image (B.coord p) ⊆
      U.biUnion (fun b => Gauge.allFaces (B.coord (p+1) b)) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,he⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨b,hb,(Gauge.mem_faces _ _).mpr (B.faces p a b he)⟩
  rw [← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card h).trans ?_
  apply Finset.card_biUnion_le_card_mul
  exact fun _ _ => Gauge.faces_card _

end
end PolymerGas.Thermal
