import PolymerGas.Activity.StaticPair
import PolymerGas.Activity.FiniteLog
import PolymerGas.Activity.RealTrace
import PolymerGas.Activity.RealCluster

/-! The actual regrouped logarithm is real at zero sources. -/

namespace PolymerGas.Activity
open Cubical ComplexConjugate
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} (t : ℝ) {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)

theorem real_pair_kernel (hq : 1 < q+1+1)
    (i j : Labels T N D L k q)
    (hi : Sum.elim (traceE t J 0) (traceM h t K 0) i ≠ 0)
    (hj : Sum.elim (traceE t J 0) (traceM h t K 0) j ≠ 0) :
    conj (pairKernel h (by omega) T N L i j) = pairKernel h (by omega) T N L i j := by
  rcases i with x|y <;> rcases j with u|v
  · simp only [pairKernel,Gas.zeta]; split <;> simp
  · simp only [pairKernel,Gas.zeta,static_pair t h J K x v hq hi hj,sub_self,map_zero]
  · simp only [pairKernel,Gas.zeta,static_pair t h J K u y hq hj hi,sub_self,map_zero]
  · simp only [pairKernel,Gas.zeta]; split <;> simp

set_option maxHeartbeats 600000 in
theorem origin_real {ε β Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hL : errorBound D m L ≤ 1 / 2) :
    (traceLog h J K 0 0 (TimeBlocks.balanced M m hM) β).im = 0 := by
  have hh := physical_stable h J K 0 0 hr hm hM hJ hK
    (by intros; rfl) (by intros; rfl) (by intro i; simpa using hr.source) hL
  have hd := hr.range
  apply Complex.conj_eq_iff_im.mp
  rw [traceLog,map_add,real_factorLog]
  congr 1
  refine regrouped_real hh hL
    (real_gas _ k M β J K (hr.duration_pos.le.trans hr.cold)) ?_
    (real_pair_kernel (β/M) h J K (by omega))
  rintro (x|y)
  · exact real_electric (β/M) J x
  · exact real_magnetic (β/M) h K y

end
end PolymerGas.Activity
