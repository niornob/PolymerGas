import PolymerGas.Activity.StaticPhase
import PolymerGas.Activity.RealWeights
import PolymerGas.Activity.PhysicalKP

/-! Every contributing mixed pair has phase one at the origin of source space. -/

namespace PolymerGas.Activity
open Cubical Gas Quantum ComplexConjugate
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} (t : ℝ) {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (x : Electric T N D L k) (y : Magnetic T N D L q)

theorem real_electric : conj (traceE t J 0 x) = traceE t J 0 x := by
  rw [traceE,rawTraceE,weight,map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    electric_conj (torus (ZMod N) D L) (k+1) t J i (x.val i)

theorem real_magnetic : conj (traceM h t K 0 y) = traceM h t K 0 y := by
  rw [traceM,rawTraceM,weight,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Gas.magnetic,map_div₀,static_W _ (k+1) t K,static_W _ (k+1) t K]

theorem electric_slab (hx : traceE t J 0 x ≠ 0) (i : ZMod M) (b) :
    x.val (.inl (i,b)) = 0 := by
  by_contra hn
  apply hx
  rw [traceE,rawTraceE,weight]
  apply Finset.prod_eq_zero (Finset.mem_univ (.inl (i,b)))
  change Gas.electric (Vpar t 0) (x.val (.inl (i,b))) = 0
  rw [static_electric,delta,if_neg hn]

theorem magnetic_slice (hy : traceM h t K 0 y ≠ 0) (i : ZMod M) (b) :
    unpair h y.val (.inr (i,b)) = 0 := by
  by_contra hn
  apply hy
  rw [traceM,rawTraceM,weight]
  apply Finset.prod_eq_zero (Finset.mem_univ (.inr (i,b)))
  change Gas.magnetic (Wperp (k+1) t 0) (unpair h y.val (.inr (i,b))) = 0
  rw [static_magnetic,delta,if_neg hn]

theorem static_pair (hq : 1 < q+1+1)
    (hx : traceE t J 0 x ≠ 0) (hy : traceM h t K 0 y ≠ 0) :
    pairPhase h (by omega) x y = 1 := by
  have he := static_dot (torus (ZMod N) D L) ((k:ℤ)+1) _ _ (filling (by omega) x)
    (unpair_filling h hq y) (magnetic_slice t h K y hy)
    (by rw [filling_boundary]; exact electric_slab t J x hx)
  rw [pairPhase,he,neg_zero,AddChar.map_zero_eq_one]

end
end PolymerGas.Activity
