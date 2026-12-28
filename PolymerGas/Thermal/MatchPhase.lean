import PolymerGas.Thermal.MatchSums
import PolymerGas.Thermal.UnpairMatch
import PolymerGas.Thermal.BoundaryMatch
import PolymerGas.Thermal.FillingBand

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Matrix Duality

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {p q : ℤ} {c : ZMod B} {C : TimeCover b B a}

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "V" => dual (ZMod N) D L

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

theorem filling_in_band {Z : Cellular (ZMod N)} {G : Grid Z D L} {d : Bool}
    (x : Small G (equalBlocks B a) d p)
    (hx : InBand (equalBlocks B a) d r c x.val) :
    InBand (equalBlocks B a) d (r+L) c (filling hp x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.property.2.1
  have hi' := hx i hi
  rw [time_address G] at hi'
  intro j hj
  rw [time_address G]
  have hs : 8 * (supp x).card < L := x.property.2.2.2
  have hu : 0 < (supp x).card := Finset.card_pos.mpr (supp_nonempty x)
  exact hi'.trans ((band_width hp x _ (.inl ⟨i,hi,rfl⟩) _ (.inr ⟨j,hj,rfl⟩)).mono (by omega))

variable {z : Electric (equalBlocks B a) N D L p} {w : Electric (equalBlocks b a) N D L p}
    {u : Magnetic (equalBlocks B a) N D L q} {v : Magnetic (equalBlocks b a) N D L q}

include hq in
theorem match_phase (hz : ChainMatch C false r c z.val w.val)
    (hu : ChainMatch C true r c u.val v.val) (hr : 2*(r+L+1) < b) :
    pairPhase h hp z u = pairPhase h hp w v := by
  obtain ⟨f,hf⟩ := ChainMatch.project_exists C (by omega : 2*(r+L) < b)
    (filling_in_band hp z hz.band)
  have hb := hf.boundary hr
  rw [filling_boundary] at hb
  have hw := hb.down_unique hz
  rw [pairPhase,pairPhase_dual h hp hq w v,(unpair_match h hu).dot_eq hf (by omega) (by omega),
    ← unpair_filling h hq v,Cellular.stokes,hw]

end
end PolymerGas.Thermal
