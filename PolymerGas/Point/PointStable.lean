import PolymerGas.Point.ChangeBound

/-! Exact large-family correction and a nonvanishing certificate for the normalized trace. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def pointRemainder :=
  remainder pointKernel (smallWeight β J K g f M) (bigRoster N D L)
    (bigCoefficient β J K g f M) outerMultiplier

def pointRemainderMass :=
  remainderMass pointKernel (smallWeight β J K g f M) (bigRoster N D L)
    (bigMass β J K g f M) outerMultiplier

def reducedPointLog :=
  clusterLog pointKernel (smallWeight β J K g f M) + Complex.log (1 + pointRemainder β J K g f M)

def PointStable (ε : ℝ) : Prop :=
  let Z := normalizedPoint β J K g f M
  let R := pointRemainder β J K g f M
  let V := pointRemainderMass β J K g f M
  Z = partition pointKernel (smallWeight β J K g f M) * (1 + R) ∧
  ‖R‖ ≤ V ∧ V ≤ ε ∧ Summable (fun n => ‖logTerm R n‖) ∧
  HasSum (logTerm R) (Complex.log (1+R)) ∧ ‖Complex.log (1+R)‖ ≤ 2 * ‖R‖ ∧
  Complex.exp (reducedPointLog β J K g f M) = Z ∧ Z ≠ 0

theorem subfamily_of_erase {I : Type} {s t : Finset I} (h : t ∈ s.powerset.erase ∅) :
    t ⊆ s := Finset.mem_powerset.mp (Finset.mem_erase.mp h).2

theorem point_stable (hd : 3 ≤ D) (hl : 16 ≤ L) (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    {γ ε : ℝ} (h : TestBound (doubleWeight β J K g f M γ) (fieldCost γ))
    (he : allowance (bigRoster N D L) (bigMass β J K g f M) (fieldCost γ) ≤ ε)
    (hs : ε ≤ 1/2) : PointStable β J K g f M ε := by
  have hh := quantum_projection pointKernel (smallWeight β J K g f M) (smallCost γ)
    (bigRoster N D L) (bigMass β J K g f M) (fieldCost γ) (bigCoefficient β J K g f M)
    outerMultiplier (kernel_symmetric hd hl) kernel_norm (small_kp β J K g f M hd hl h)
    (fun _ _ => norm_nonneg _)
    (fun A hA => big_norm β J K g f M A (subfamily_of_erase hA))
    (fun A _ => outer_norm A)
    (fun A hA => change_bound β J K g f M hd hl h A (subfamily_of_erase hA))
    (big_empty β J K g f M) outer_empty (he.trans hs)
  unfold PointStable
  rw [point_projection β J K g f M hd hl hb hj]
  exact ⟨hh.1,hh.2.1,hh.2.2.1.trans he,hh.2.2.2⟩

end
end PolymerGas.Point
