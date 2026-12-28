import PolymerGas.Activity.PairedRoster
import PolymerGas.Activity.Amplitude
import PolymerGas.Activity.Regroup

/-! The normalized zero-background sum over all separated families on
the actual primal and oriented dual grids, with no restriction on N. -/

namespace PolymerGas.Activity
open Cubical Duality Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (W : Spacetime.Cell (torus (ZMod N) D L) (p+1+1) M → ZMod N → ℂ)
    (V : Spacetime.Cell (torus (ZMod N) D L) (p+1) M → ZMod N → ℂ)

omit [NeZero m] in
private theorem reverse_gas (T : TimeBlocks M m) :
    (∑ r : Full (orientedGrid (ZMod N) D L) T true q,
      ∑ s : Full (primalGrid (ZMod N) D L) T false p,
      contribution h (wtE V) (fun y => wtM W (unpair h y)) (roster s) (roster r)) =
      fullGas h (wtE V) (fun y => wtM W (unpair h y)) T := Finset.sum_comm

set_option maxHeartbeats 550000 in
private theorem magnetic_stage (T : TimeBlocks M m) (hw : ∀ i, W i 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized (productDual (torus (ZMod N) D L) M) p 0 0 W V =
      (∑ r : Full (orientedGrid (ZMod N) D L) T true q,
      ∑ x : electricClass (product (torus (ZMod N) D L) M) p 0,
        wtM W (unpair h (Contact.assemble r).val) * wtE V x.val *
          neutral (productDual (torus (ZMod N) D L) M) p (unpair h (Contact.assemble r).val) x.val) := by
  let X := torus (ZMod N) D L
  let Y := productDual X M
  let H := orientedGrid (ZMod N) D L
  let e := (aligned (dual (ZMod N) D L) D M (p+1+1) (q+1) h).toEquiv
  let f := fun u x => wtM W u * wtE V x * neutral Y p u x
  have hm (y) (hy : y ∈ magneticClass Y p 0) :
      ((product (dualGrid (ZMod N) D L) M).bd q).mulVecLin (e y) = 0 :=
    aligned_closed h _ hy
  calc
    _ = ∑ y : magneticClass Y p 0, ∑ x : electricClass (product X M) p 0, f y.val x.val := by
      refine (closed Y p 0 0 W V hw hv).trans ?_
      refine total_congr fun y => total_congr fun x => ?_
      unfold f neutral phase
      erw [dif_pos y.property,dif_pos x.property]
      rfl
    _ = ∑ r : Full H T true q, ∑ x : electricClass (product X M) p 0,
        f (unpair h (Contact.assemble r).val) x.val := by
      refine transport_sum (H.block_rows T true q) e (magneticClass Y p 0) hm
        (fun y => ∑ x : electricClass (product X M) p 0, f y x.val) ?_
      intro y hy
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold f neutral phase
      erw [dif_neg hy,mul_zero]

set_option maxHeartbeats 550000 in
omit [NeZero m] in
private theorem factor_stage (T : TimeBlocks M m) (hw : ∀ i, W i 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0)
    (r : Full (orientedGrid (ZMod N) D L) T true q)
    (s : Full (primalGrid (ZMod N) D L) T false p) :
    wtM W (unpair h (Contact.assemble r).val) * wtE V (Contact.assemble s).val *
          neutral (productDual (torus (ZMod N) D L) M) p (unpair h (Contact.assemble r).val) (Contact.assemble s).val =
      contribution h (wtE V) (fun y => wtM W (unpair h y)) (roster s) (roster r) := by
  unfold contribution totalPhase
  rw [roster_product,roster_product,roster_sum,roster_sum,
    magnetic_roster h W r hw,wtE_family (X := product (torus (ZMod N) D L) M) p V hv s,unpair_total h r,mul_comm (∏ i ∈ r.val, wtM W (unpair h i.val))]
  rfl

private theorem off_class {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (Y : Dual X) (p : ℤ) (u : Y.Col (p+1+1)) (v : X.Col (p+1))
    (hv : v ∉ electricClass X p 0) : neutral Y p u v = 0 := by
  unfold neutral phase
  split
  · erw [dif_neg hv]
  · rfl

private theorem electric_generic {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℤ)
    {G : Contact (X.cell (p+1))} (loc : G.LocalRows (X.bd p))
    [enum : Fintype (G.Family (X.bd p))] (f : X.Col (p+1) → ℂ) (t : G.Family (X.bd p) → ℂ)
    (hf : ∀ x ∉ electricClass X p 0, f x = 0)
    (ht : ∀ s : G.Family (X.bd p), f (Contact.assemble s).val = t s) :
    (∑ x : electricClass X p 0, f x.val) = ∑ s, t s := by
  have hc (x) (hx : x ∈ electricClass X p 0) : (X.bd p).mulVecLin x = 0 := by
    obtain ⟨a,ha⟩ := hx
    rw [sub_zero] at ha
    rw [← ha]
    exact X.boundary_boundary _ _
  refine (Contact.sum_families loc (electricClass X p 0) hc f hf).trans ?_
  exact total_congr ht

set_option maxHeartbeats 550000 in
private theorem electric_stage (T : TimeBlocks M m) (hw : ∀ i, W i 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0)
    (r : Full (orientedGrid (ZMod N) D L) T true q) :
    (∑ x : electricClass (product (torus (ZMod N) D L) M) p 0,
        wtM W (unpair h (Contact.assemble r).val) * wtE V x.val *
          neutral (productDual (torus (ZMod N) D L) M) p (unpair h (Contact.assemble r).val) x.val) = ∑ s : Full (primalGrid (ZMod N) D L) T false p,
      contribution h (wtE V) (fun y => wtM W (unpair h y)) (roster s) (roster r) := by
  let X := torus (ZMod N) D L
  let Y := productDual X M
  let G := primalGrid (ZMod N) D L
  let f := fun u x => wtM W u * wtE V x * neutral Y p u x
  refine electric_generic (product X M) p (G.block_rows T false p)
    (enum := inferInstanceAs (Fintype (Full G T false p))) (f (unpair h (Contact.assemble r).val)) _ ?_
    (factor_stage h W V T hw hv r)
  intro x hx
  unfold f
  rw [off_class Y p _ x hx,mul_zero]

set_option maxHeartbeats 550000 in
theorem normalized_rosters (T : TimeBlocks M m) (hw : ∀ i, W i 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized (productDual (torus (ZMod N) D L) M) p 0 0 W V =
      fullGas h (wtE V) (fun y => wtM W (unpair h y)) T := by
  refine (magnetic_stage h W V T hw hv).trans ?_
  refine Eq.trans ?_ (reverse_gas h W V T)
  refine total_congr fun r => ?_
  exact electric_stage h W V T hw hv r

end
end PolymerGas.Activity
