import PolymerGas.Thermal.LabelMatch
import PolymerGas.Thermal.MatchPhase

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {p q : ℤ} {c : ZMod B} {C : TimeCover b B a}
    {M m : ℕ} [NeZero M] [NeZero m] {T : TimeBlocks M m}

local notation "topLabels" => Labels (equalBlocks B a) N D L p q
local notation "lowLabels" => Labels (equalBlocks b a) N D L p q

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    {z z' : Labels (equalBlocks B a) N D L p q} {w w' : Labels (equalBlocks b a) N D L p q}

include hq in
theorem LabelMatch.kernel (hz : LabelMatch C r c z w) (hz' : LabelMatch C r c z' w')
    (hr : 2*(r+L+1) < b) :
    pairKernel h hp (equalBlocks B a) N L z z' =
      pairKernel h hp (equalBlocks b a) N L w w' := by
  rcases z with z|z <;> rcases w with w|w <;> rcases z' with z'|z' <;>
    rcases w' with w'|w' <;> simp only [LabelMatch] at hz hz' <;> try contradiction
  · have he : Activity.separated z z' ↔ Activity.separated w w' :=
      hz.apart (primalGrid (ZMod N) D L) hz' (by omega)
    simp only [pairKernel,zeta,he]
  · exact congrArg (fun x : ℂ => x - 1) (match_phase h hp hq (z := z) (w := w)
      (u := z') (v := w') hz hz' hr)
  · exact congrArg (fun x : ℂ => x - 1) (match_phase h hp hq (z := z') (w := w')
      (u := z) (v := w) hz' hz hr)
  · have he : Activity.separated z z' ↔ Activity.separated w w' :=
      hz.apart (orientedGrid (ZMod N) D L) hz' (by omega)
    simp only [pairKernel,zeta,he]

end
end PolymerGas.Thermal
