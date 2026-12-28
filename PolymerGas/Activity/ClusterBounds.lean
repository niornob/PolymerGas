import PolymerGas.Activity.TraceWeights

/-! Theorem 4.3(ii) in the indexing convention of Trace.V and Trace.W.
The physical dimension of an electric defect is P = k+2. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

set_option maxHeartbeats 600000 in
theorem cluster_bounds (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s) :
    Bounds (pairKernel h (by omega) (TimeBlocks.balanced M m hM) N L)
      (Sum.elim (traceE (β/M) J f) (traceM h (β/M) K g))
      (Sum.elim siteSize siteSize) D L m := by
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hl (c) := source_pair (g c) (f c) (hg c) (hf c) (hs c)
  have he := extended_bounds h _ _ J K f g (by omega) hr hJ hK
    (fun c => (hl c).2) (fun c => (hl c).1) ht ht
  let T := TimeBlocks.balanced M m hM
  have ee : electricZ (T := T) (fun _ => β/M) (fun _ => β/M) J f = traceE (β/M) J f :=
    funext (electricZ_eq _ _ _)
  have em : magneticZ (T := T) h (fun _ => β/M) (fun _ => β/M) K g (k+2) =
      traceM h (β/M) K g := funext (magneticZ_eq _ _ _ _)
  rw [← ee,← em]
  exact he

end
end PolymerGas.Activity
