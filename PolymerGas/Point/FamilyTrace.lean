import PolymerGas.Point.Admissible
import PolymerGas.Point.Assembly
import PolymerGas.Point.SpatialGraph

/-! Only global filling constraints are tested after the locally legal components have been assembled. -/

namespace PolymerGas.Point
open Quantum Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

def fieldWeight (M : ℕ) [NeZero M] (x : Field X) :=
  grouped X β J K g f (labels X x) (edgesOf X x) (flux X x) M (powersOf X x)

def globalPhase (x : Field X) :=
  fiberTrace X 0 (flux X x) (powersOf X x).1 (powersOf X x).2 (labels X x)

theorem legal_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      pointFactor X β J K =
    ∑ x : {x : Field X // Legal X x}, fieldWeight X β J K g f M x.val * globalPhase X x.val := by
  let w := fun z : Data X => grouped X β J K g f z.2.1 z.2.2.1 z.1 M z.2.2.2 *
    fiberTrace X 0 z.1 z.2.2.2.1 z.2.2.2.2 z.2.1
  calc
    _ = ∑ z : Data X, w z := by
      rw [grouped_trace,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type]
    _ = _ := by
      symm
      refine Fintype.sum_of_injective _ (read_injective X) _ w ?_ (fun _ => rfl)
      rintro ⟨σ,l,E,p⟩ h
      by_contra hn
      exact h (admissible X β J K g f l E σ M p hn)

theorem family_trace (M : ℕ) [NeZero M] {G : Contact (Site X)} (hG : LocalGraph X G) :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      pointFactor X β J K =
    ∑ s : Compatible X G, fieldWeight X β J K g f M (Contact.assemble s.val).val *
      globalPhase X (Contact.assemble s.val).val := by
  rw [legal_trace,← (components X hG).symm.sum_comp]
  rfl

theorem global_norm {x : Field X} (hx : Legal X x) : ‖globalPhase X x‖ ≤ 1 := by
  unfold globalPhase
  by_cases hs : flux X x ∈ LinearMap.range (X.d ((0:ℤ)+1))
  · by_cases hn : (powersOf X x).2 ∈ LinearMap.range (X.boundary ((0:ℤ)+1))
    · obtain ⟨F,hF⟩ := hn
      rw [fiber_filling X 0 _ _ _ _ hs (sub_eq_zero.mpr hx.shift) F hF,AddChar.norm_apply]
    · rw [fiber_vanish X 0 _ _ _ _ (.inr hn),norm_zero]
      exact zero_le_one
  · rw [fiber_empty X 0 _ _ _ _ hs,norm_zero]
    exact zero_le_one

end
end PolymerGas.Point
