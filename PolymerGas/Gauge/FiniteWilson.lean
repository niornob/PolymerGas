import PolymerGas.Gauge.Selection
import PolymerGas.Gauge.SlabTwist

/-! The finite conclusions of Proposition 6.3 use no external limit. -/
namespace PolymerGas.Gauge
open Cubical Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)
    (β k : ℝ) (J : X.cell p → ℝ)

theorem one_point (z : X.Col (p+1)) :
    reading β (H X p J (fun _ => k)) (wilson X p z) =
      (event (prcm (β*k) X p) (fills X p z) : ℂ) := by
  rw [wilson_reading,show openLaw (β*k) X p = _ from funext (open_eq_prcm (β*k) X p)]

variable {d L : ℕ} [NeZero L] (m : ZMod L) (hm : m ≠ 0)
    (α : ((torus (ZMod N) d L).presentation p).H)
    (o : Listing (PairOf p α))
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

def relativeMean (t : ℝ) : ℂ :=
  ∑ φ, ∑ y, (jointLaw t (A) p φ y : ℂ) *
    (phase (A) p φ (embedSlice p (0 : ZMod L) (chosen p m α o y).1.val.val) *
      phase (A) p φ (-embedSlice p m (chosen p m α o y).2.val.val))

theorem relative_mean (t : ℝ) :
    relativeMean p m α o t = (selectedProb p m α o t : ℂ) :=
  selected_mean p m α o t

theorem slab_prcm (t : ℝ) :
    event (prcm t (A) p) (slabEvent p m α) = slabProb p m α t := by
  rw [slabProb,show openLaw t (A) p = _ from funext (open_eq_prcm t (A) p)]

include hm in
theorem product_twist (hβ : 0 < β) (η : (T).Col (p+1)) (hη : (T).d (p+1) η = 0)
    (ξ : (A).Col (p+1+1)) (hc : (A).d (p+1+1) ξ = 0)
    (he : pairing (A) p ξ hc = pairing (A) p (productFlux p η) (flux_closed p η hη)) :
    1 - Real.exp (-β * cost (A) p β k ξ) =
      event (prcm (β*k) (A) p)
        (fun y => ∃ a, evaluate (T) p η hη a ≠ 0 ∧ slabEvent p m a y) := by
  rw [← show openLaw (β*k) (A) p = _ from funext (open_eq_prcm (β*k) (A) p)]
  exact two_slab_twist p m hm ξ hc _ (he.trans (flux_class p η hη)) β k hβ

end
end PolymerGas.Gauge
