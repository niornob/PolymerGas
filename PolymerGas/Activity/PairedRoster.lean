import PolymerGas.Activity.TransportSum

/-! Carry the magnetic boundary class to the oriented grid before taking components.
The signed map permutes supports, so the weights still factor over the family. -/

namespace PolymerGas.Activity
open Cubical Duality Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (W : Spacetime.Cell (torus (ZMod N) D L) (p+1+1) M → ZMod N → ℂ)
    (V : Spacetime.Cell (torus (ZMod N) D L) (p+1) M → ZMod N → ℂ)

omit [NeZero m] [NeZero N] in
theorem aligned_closed (x : Spacetime.Col (torus (ZMod N) D L) (p+1+1) M)
    (hx : x ∈ magneticClass (productDual (torus (ZMod N) D L) M) p 0) :
    (product (dualGrid (ZMod N) D L) M).boundary q
      (aligned (dual (ZMod N) D L) D M (p+1+1) (q+1) h x) = 0 := by
  let Y := productDual (torus (ZMod N) D L) M
  have hc : Y.boundary (p+1+1) x = 0 := by
    obtain ⟨a,ha⟩ := hx
    rw [sub_zero] at ha
    rw [← ha]
    exact Y.boundary_boundary _ _
  rw [aligned_boundary (dual (ZMod N) D L) D M (p+1+1) q (by omega),hc,map_zero]

variable (r : Full (orientedGrid (ZMod N) D L) T true q)

omit [NeZero m] [NeZero N] in
theorem unpair_total :
    unpair h (Contact.assemble r).val = ∑ i ∈ r.val, unpair h i.val := by
  unfold unpair
  change (aligned (dual (ZMod N) D L) D M (p+1+1) (q+1) h).symm (∑ i ∈ r.val, i.val) = _
  rw [map_sum]

omit [NeZero m] [NeZero N] in
theorem magnetic_roster (hw : ∀ i, W i 0 ≠ 0) :
    wtM W (unpair h (Contact.assemble r).val) =
      ∏ i ∈ r.val, wtM W (unpair h i.val) := by
  rw [unpair_total]
  unfold wtM
  rw [Finset.prod_comm (s := r.val)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  refine single_factor r.val (fun a => unpair h a.val i) (magnetic (W i))
    (magnetic_zero _ (hw _)) ?_
  intro a ha b hb ea eb
  exact Contact.unique_at r _ a ha b hb (unpair_ne h a.val i ea) (unpair_ne h b.val i eb)

end
end PolymerGas.Activity
