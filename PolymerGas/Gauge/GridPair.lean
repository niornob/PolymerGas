import PolymerGas.Cubical.ProductSigns
import PolymerGas.Gauge.ElectricTrace
import PolymerGas.Gauge.Components

/-! Pair the primal torus with the reoriented dual grid in physical degrees.
Keep the next incidence beyond the electric checks to test closedness. -/
namespace PolymerGas.Gauge
open Duality Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R d L
local notation "Y" => dualGrid R d L

def across (N d L : ℕ) [NeZero L] (i k : ℤ) (h : k = d-i) :
    (torus (ZMod N) d L).cell i ≃ (dualGrid (ZMod N) d L).cell k :=
  (Cubical.pairing d L i).trans ((Equiv.cast (congrArg (Cell d L) h.symm)).trans
    (gridCell (ZMod N) d L k))

theorem across_inc (i k : ℤ) (h : k+1 = d-i) (a : (X).cell i) (b : (X).cell (i+1)) :
    (X).bd i a b =
    (Y).bd k (across N d L (i+1) k (by omega) b) (across N d L i (k+1) h a) := by
  have he (j l : ℤ) (hj : l = d-j) (x : (X).cell j) :
      across N d L j l hj x =
        gridCell R d L l ⟨partner x.val, by subst l; exact (Cubical.pairing d L j x).property⟩ := by
    subst l
    rfl
  rw [he, he, grid_entry]
  exact (dual_incidence R a.val b.val).symm

def electricPair (N d L : ℕ) [NeZero L] (s : ℕ) (hd : d = 2*(s+2)) :
    SpatialPair (torus (ZMod N) d L) (dualGrid (ZMod N) d L) (s+2) s where
  lower := across N d L _ _ (by omega)
  middle := across N d L _ _ (by omega)
  upper := across N d L _ _ (by omega)
  lower_inc := across_inc _ _ (by omega)
  upper_inc := across_inc _ _ (by omega)

variable (s : ℕ) (hd : d = 2*(s+2))

def signedLabel (hd : d = 2*(s+2)) (a : (X).Col (↑(s+2 : ℕ))) : (Y).Col (s+1+1) :=
  a ∘ (electricPair N d L s hd).lower.symm

theorem signed_closed (a : (X).Col (↑(s+2 : ℕ))) (ha : (X).boundary (s+1) a = 0) :
    (Y).d (s+1+1) (signedLabel s hd a) = 0 := by
  funext j
  obtain ⟨i,rfl⟩ := (across N d L (s+1) (s+1+1+1) (by omega)).surjective j
  rw [Cellular.d_apply]
  refine Eq.trans ?_ (congrFun ha i)
  rw [Cellular.boundary_apply]
  symm
  apply Fintype.sum_equiv (electricPair N d L s hd).lower
  intro b
  rw [across_inc (N := N) (s+1) (s+1+1) (by omega)]
  simp only [signedLabel, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

variable [NeZero N]
theorem signed_exact (a : (X).Col (↑(s+2 : ℕ))) :
    signedLabel s hd a ∈ LinearMap.range ((Y).d (s+1)) ↔
      a ∈ LinearMap.range ((X).boundary (↑(s+2 : ℕ))) := by
  rw [← defect_pos (Y) s (fun _ => 1) 1]
  exact electric_allowed (X) (s+2) (fun _ => 1) 1 (electricPair N d L s hd) a

end
end PolymerGas.Gauge
