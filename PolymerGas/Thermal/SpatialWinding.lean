import PolymerGas.Cubical.ProductSigns
import PolymerGas.Thermal.ComponentEvent

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

/-- The component of an occupied root is closed and represents a
nonzero homology class over the given coefficient ring. -/
def Winds {N : ℕ} (X : Cellular (ZMod N)) (p : ℤ) (G : Contact (X.cell (p+1)))
    (x : X.Col (p+1)) : Prop :=
  ∃ i, x i ≠ 0 ∧ X.boundary p (G.piece x i) = 0 ∧
    ¬ ∃ f, X.boundary (p+1) f = G.piece x i

variable {N D L : ℕ} [NeZero N] [NeZero L] {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L

omit [NeZero N] in
theorem occupied_mass {A : Type} [Fintype A] (z : A → ZMod N) :
    (sites z).card = mass z := by
  rw [mass_card]
  congr 1
  ext i
  simp

theorem nonbounding_mass (z : (X).Col (p+1)) (hc : (X).boundary p z = 0)
    (hn : ¬ ∃ f, (X).boundary (p+1) f = z) : L^(p+1).toNat ≤ mass z := by
  let u : ((X).presentation p).Cycle := ⟨z,hc⟩
  have hu : ((X).presentation p).proj u ≠ 0 := by
    rw [Ne,Presentation.proj_zero_iff]
    rintro ⟨f,hf⟩
    exact hn ⟨f,congrArg Subtype.val hf⟩
  rw [mass_card]
  exact winding_support u hu

theorem electric_size {G : Contact ((X).cell (p+1))} {x : (X).Col (p+1)}
    (hx : Winds (X) p G x) : HasComponent G (L^(p+1).toNat) x := by
  obtain ⟨i,hi,hc,hn⟩ := hx
  have h := nonbounding_mass _ hc hn
  rw [← occupied_mass] at h
  exact ⟨i,hi,h⟩

theorem magnetic_size {G : Contact ((Y).cell (p+1))} {x : (Y).Col (p+1)}
    (hx : Winds (Y) p G x) : HasComponent G (L^(p+1).toNat) x := by
  obtain ⟨i,hi,hc,hn⟩ := hx
  refine ⟨i,hi,?_⟩
  rw [occupied_mass,← signs_mass (p+1)]
  apply nonbounding_mass (p := p)
  · rw [signs_boundary,hc,map_zero]
  · rintro ⟨f,hf⟩
    obtain ⟨g,rfl⟩ := (removeSigns N D L (p+1+1)).surjective f
    rw [signs_boundary] at hf
    exact hn ⟨g,(removeSigns N D L (p+1)).injective hf⟩

variable {k q : ℕ} (h : (k : ℤ)+1+1+(q+1)+1 = D)

def electricWinding (k : ℕ) :
    Set ((X).Col ((k:ℤ)+1) × (X).Col ((k:ℤ)+1+1+1)) :=
  {z | Winds (X) k ((primalGrid (ZMod N) D L).touch ((k:ℤ)+1)) z.1}

def magneticWinding :
    Set ((X).Col ((k:ℤ)+1) × (X).Col ((k:ℤ)+1+1+1)) :=
  {z | Winds (Y) q ((orientedGrid (ZMod N) D L).touch ((q:ℤ)+1)) (dualRead h z.2)}

theorem winding_subset :
    electricWinding (N := N) (D := D) (L := L) k ⊆ componentEvent h (L^(k+1)) ∧
    magneticWinding (N := N) (L := L) h ⊆ componentEvent h (L^(q+1)) := by
  constructor
  · intro z hz
    left
    simpa using electric_size (p := k) (N := N) (D := D) (L := L)
      (G := (primalGrid (ZMod N) D L).touch ((k:ℤ)+1)) (x := z.1) hz
  · intro z hz
    right
    simpa using magnetic_size (p := q) (N := N) (D := D) (L := L)
      (G := (orientedGrid (ZMod N) D L).touch ((q:ℤ)+1)) (x := dualRead h z.2) hz

end
end PolymerGas.Thermal
