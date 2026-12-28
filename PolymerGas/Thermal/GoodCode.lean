import PolymerGas.Thermal.Repair
import PolymerGas.Thermal.GoodEvent
import PolymerGas.Thermal.LabelRestriction
import PolymerGas.Thermal.CodeSector

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)

def primalRepair (a : (X).Col ((k:ℤ)+1)) :=
  (-1 : ZMod N)^(k+1+1) • repair (G) (p := k) (by positivity) t hL a

def dualRepair (b : (X).Col ((k:ℤ)+1+1+1)) :=
  repair (H) (p := q) (by omega) t hL (dualRead h b) ∘ (P).middle

def sectorRepair (a : (X).Col ((k:ℤ)+1)) (b : (X).Col ((k:ℤ)+1+1+1)) :=
  pauliRepair (X) (k+1) (primalRepair t hL a) (dualRepair h t hL b)

variable (a : (torus (ZMod N) D L).Col ((k:ℤ)+1))
    (b : (torus (ZMod N) D L).Col ((k:ℤ)+1+1+1))

theorem primalRepair_label (ha : ∃ j, starLabel (X) (k+1) j = a)
    (hs : ¬ HasComponent ((G).touch ((k:ℤ)+1)) (t+1) a) :
    starLabel (X) (k+1) (primalRepair t hL a) = a := by
  have hx : (X).boundary k a = 0 := by
    obtain ⟨j,rfl⟩ := ha
    rw [starLabel,map_smul]
    exact (congrArg (fun z => (-1 : ZMod N)^(k+1+1) • z)
      ((X).boundary_boundary k j)).trans (smul_zero _)
  rw [starLabel,primalRepair,map_smul,smul_smul,← mul_pow]
  simp only [neg_mul_neg,one_mul,one_pow,one_smul]
  exact repair_boundary (G) (p := k) (by positivity) t hL a hx hs

theorem dualRepair_label (hb : ∃ u, (X).d (((k+1:ℕ):ℤ)+1) u = b)
    (hs : ¬ HasComponent ((H).touch (q+1)) (t+1) (dualRead h b)) :
    (X).d (((k+1:ℕ):ℤ)+1) (dualRepair h t hL b) = b := by
  have hx : (Y).boundary q (dualRead h b) = 0 := by
    obtain ⟨u,rfl⟩ := hb
    rw [dualRead_pair,dual_label]
    exact (Y).boundary_boundary q _
  have hf := repair_boundary (H) (p := q) (by omega) t hL (dualRead h b) hx hs
  apply (P).upper.symm.surjective.injective_comp_right
  dsimp only
  rw [dual_label,← dualRead_pair h]
  simpa only [dualRepair,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hf

/-- Every vector in a good sector is taken into the code, including when
the sector is zero. No global choice of a preimage of either label is used. -/
theorem good_sector_code (hs : (a,b) ∈ goodEvent h t) (v : State (X) (k+1)) :
    sectorRepair h t hL a b *ᵥ (syndrome (X) (k+1) a b *ᵥ v) ∈ code (X) (k+1) := by
  by_cases hn : syndrome (X) (k+1) a b = 0
  · rw [hn,zero_mulVec,mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨ha,hb⟩ := realized_sector hn
  exact repaired_code (P) _ _ (primalRepair_label t hL a ha (fun h' => hs (Or.inl h')))
    (dualRepair_label h t hL b hb (fun h' => hs (Or.inr h'))) v

end
end PolymerGas.Thermal
