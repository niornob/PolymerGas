import PolymerGas.Activity.Split
import PolymerGas.Activity.LargeMass
import PolymerGas.Activity.SmallMass

/-! One species contributes a rooted bound and a dressed mass at the complementary cutoff. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (G : Grid X D L) (d : Bool) (J : X.cell (p+1) → ℝ)
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)
    (hg : ∀ q, Function.Bijective (G.coord q)) (hreg : Extended N D P ε Jmin β s)
    (hk : (p+1+1).toNat ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c))

def Control (G : Grid X D L) (T : TimeBlocks M m) (d : Bool) (p : ℤ)
    (z : Spacetime.Col X (p+1) M → ℂ) (b : ℝ) :=
  RootBound (fun i : Small G T d p => supp i) (fun i => z i.val) D b ∧
  ∑ x ∈ large G T d p, ‖z x‖ * Real.exp (roots G T d x).card ≤ largeCost D m L

include hg hreg hk ht hu hJ hw in
theorem fine_control :
    Control G (TimeBlocks.balanced M m ht.blocks) d p (fineWeight w d u J) (N*ε) :=
  ⟨small_mass G d J w hg hreg hk ht hu hJ hw,
   large_root_sum G d J w hg hreg hk ht hu hJ hw _
    (fun _ hx => (large_iff.mp hx).1)
    (fun _ hx => (large_iff.mp hx).2.2.1)
    (fun _ hx => (large_iff.mp hx).2.2.2)⟩

end
end PolymerGas.Activity
