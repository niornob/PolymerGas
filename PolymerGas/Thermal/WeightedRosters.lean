import PolymerGas.Activity.ClosedGas

/-! Restrict by an arbitrary test of the two totals before decomposing
either boundary class. The test does not alter the canonical phase. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Duality Spacetime

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N] {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (T : TimeBlocks M m)

local notation "XT" => torus (ZMod N) D L
local notation "YT" => productDual (XT) M
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (W : Spacetime.Cell (torus (ZMod N) D L) (p+1+1) M → ZMod N → ℂ)
    (V : Spacetime.Cell (torus (ZMod N) D L) (p+1) M → ZMod N → ℂ)
    (F : (productDual (torus (ZMod N) D L) M).Col (p+1+1) → (product (torus (ZMod N) D L) M).Col (p+1) → ℂ)

def testedTerm (u : (YT).Col (p+1+1)) (v : (product (XT) M).Col (p+1)) :=
  F u v * (wtM W u * wtE V v * neutral (YT) p u v)

theorem tested_magnetic :
    (∑ u : magneticClass (YT) p 0, ∑ v : electricClass (product (XT) M) p 0,
      testedTerm W V F u.val v.val) =
    ∑ t : Full (H) T true q, ∑ v : electricClass (product (XT) M) p 0,
      testedTerm W V F (unpair h (Contact.assemble t).val) v.val := by
  let e := (aligned (dual (ZMod N) D L) D M (p+1+1) (q+1) h).toEquiv
  refine transport_sum ((H).block_rows T true q) e (magneticClass (YT) p 0)
    (fun u hu => aligned_closed h u hu)
    (fun u => ∑ v : electricClass (product (XT) M) p 0, testedTerm W V F u v.val) ?_
  intro u hu
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold testedTerm neutral phase
  erw [dif_neg hu,mul_zero,mul_zero]

theorem electric_transport {N : ℕ} [NeZero N] (Z : Cellular (ZMod N)) (p : ℤ)
    {C : Contact (Z.cell (p+1))} (loc : C.LocalRows (Z.bd p))
    [enum : Fintype (C.Family (Z.bd p))] (f : Z.Col (p+1) → ℂ)
    (hf : ∀ v ∉ electricClass Z p 0, f v = 0) :
    (∑ v : electricClass Z p 0, f v.val) = ∑ s : C.Family (Z.bd p), f (Contact.assemble s).val := by
  have hc (v) (hv : v ∈ electricClass Z p 0) : (Z.bd p).mulVecLin v = 0 := by
    obtain ⟨a,ha⟩ := hv
    rw [sub_zero] at ha
    rw [← ha]
    exact Z.boundary_boundary _ _
  exact Contact.sum_families loc (electricClass Z p 0) hc f hf

theorem tested_electric (u : (YT).Col (p+1+1)) :
    (∑ v : electricClass (product (XT) M) p 0, testedTerm W V F u v.val) =
    ∑ s : Full (G) T false p, testedTerm W V F u (Contact.assemble s).val := by
  refine electric_transport (product (XT) M) p ((G).block_rows T false p)
    (enum := inferInstanceAs (Fintype (Full (G) T false p))) (testedTerm W V F u) ?_
  intro v hv
  unfold testedTerm neutral phase
  split
  · erw [dif_neg hv,mul_zero,mul_zero]
  · rw [mul_zero,mul_zero]

omit [NeZero m] in
theorem tested_factor (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0)
    (s : Full (G) T false p) (t : Full (H) T true q) :
    testedTerm W V F (unpair h (Contact.assemble t).val) (Contact.assemble s).val =
      F (unpair h (Contact.assemble t).val) (Contact.assemble s).val *
        contribution h (wtE V) (fun y => wtM W (unpair h y)) (roster s) (roster t) := by
  unfold testedTerm contribution totalPhase
  rw [roster_product,roster_product,roster_sum,roster_sum,
    magnetic_roster h W t hw,wtE_family (X := product (XT) M) p V hv s,unpair_total h t,
    mul_comm (∏ i ∈ t.val, wtM W (unpair h i.val))]
  rfl

theorem tested_rosters (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    (∑ u : magneticClass (YT) p 0, ∑ v : electricClass (product (XT) M) p 0,
      testedTerm W V F u.val v.val) =
    ∑ s : Full (G) T false p, ∑ t : Full (H) T true q,
      F (unpair h (Contact.assemble t).val) (Contact.assemble s).val *
        contribution h (wtE V) (fun y => wtM W (unpair h y)) (roster s) (roster t) := by
  refine (tested_magnetic h T W V F).trans ?_
  conv_rhs => rw [Finset.sum_comm]
  refine total_congr fun t => (tested_electric T W V F _).trans ?_
  exact total_congr fun s => tested_factor h T W V F hw hv s t

end
end PolymerGas.Thermal
