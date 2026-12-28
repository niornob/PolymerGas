import PolymerGas

#check PolymerGas.Percolation.average
#print PolymerGas.Percolation.average
#check PolymerGas.Percolation.bitFlip
#print PolymerGas.Percolation.bitFlip
#check PolymerGas.Percolation.walsh
#print PolymerGas.Percolation.walsh
#check PolymerGas.Percolation.average_bitFlip
#print PolymerGas.Percolation.average_bitFlip
#print axioms PolymerGas.Percolation.average_bitFlip
#check PolymerGas.Percolation.walsh_bitFlip
#print PolymerGas.Percolation.walsh_bitFlip
#print axioms PolymerGas.Percolation.walsh_bitFlip
#check PolymerGas.Percolation.walsh_sq
#print PolymerGas.Percolation.walsh_sq
#print axioms PolymerGas.Percolation.walsh_sq
#check PolymerGas.Percolation.walsh_orthogonal
#print PolymerGas.Percolation.walsh_orthogonal
#print axioms PolymerGas.Percolation.walsh_orthogonal
#check PolymerGas.Percolation.coeff
#print PolymerGas.Percolation.coeff
#check PolymerGas.Percolation.walsh_kernel
#print PolymerGas.Percolation.walsh_kernel
#print axioms PolymerGas.Percolation.walsh_kernel
#check PolymerGas.Percolation.walsh_inversion
#print PolymerGas.Percolation.walsh_inversion
#print axioms PolymerGas.Percolation.walsh_inversion
#check PolymerGas.Percolation.walsh_parseval
#print PolymerGas.Percolation.walsh_parseval
#print axioms PolymerGas.Percolation.walsh_parseval
#check PolymerGas.Percolation.bitDiff
#print PolymerGas.Percolation.bitDiff
#check PolymerGas.Percolation.coeff_bitDiff
#print PolymerGas.Percolation.coeff_bitDiff
#print axioms PolymerGas.Percolation.coeff_bitDiff
#check PolymerGas.Percolation.influence
#print PolymerGas.Percolation.influence
#check PolymerGas.Percolation.influence_eq
#print PolymerGas.Percolation.influence_eq
#print axioms PolymerGas.Percolation.influence_eq
#check PolymerGas.Percolation.total_influence
#print PolymerGas.Percolation.total_influence
#print axioms PolymerGas.Percolation.total_influence
#check PolymerGas.Percolation.mean
#print PolymerGas.Percolation.mean
#check PolymerGas.Percolation.total_pos
#print PolymerGas.Percolation.total_pos
#print axioms PolymerGas.Percolation.total_pos
#check PolymerGas.Percolation.mean_compare
#print PolymerGas.Percolation.mean_compare
#print axioms PolymerGas.Percolation.mean_compare
#check PolymerGas.Percolation.sliceMass
#print PolymerGas.Percolation.sliceMass
#check PolymerGas.Percolation.prefixMass
#print PolymerGas.Percolation.prefixMass
#check PolymerGas.Percolation.branch
#print PolymerGas.Percolation.branch
#check PolymerGas.Percolation.bitMean
#print PolymerGas.Percolation.bitMean
#check PolymerGas.Percolation.slice_pos
#print PolymerGas.Percolation.slice_pos
#print axioms PolymerGas.Percolation.slice_pos
#check PolymerGas.Percolation.bitMean_eq
#print PolymerGas.Percolation.bitMean_eq
#print axioms PolymerGas.Percolation.bitMean_eq
#check PolymerGas.Percolation.slice_cross
#print PolymerGas.Percolation.slice_cross
#print axioms PolymerGas.Percolation.slice_cross
#check PolymerGas.Percolation.branch_le
#print PolymerGas.Percolation.branch_le
#print axioms PolymerGas.Percolation.branch_le
#check PolymerGas.Percolation.prefix_influence
#print PolymerGas.Percolation.prefix_influence
#print axioms PolymerGas.Percolation.prefix_influence

#check PolymerGas.Percolation.crossing
#print PolymerGas.Percolation.crossing
#check PolymerGas.Percolation.crossing_card
#print PolymerGas.Percolation.crossing_card
#print axioms PolymerGas.Percolation.crossing_card
#check PolymerGas.Percolation.block_flip_bound
#print PolymerGas.Percolation.block_flip_bound
#print axioms PolymerGas.Percolation.block_flip_bound

namespace PolymerGas.Review
open Percolation
noncomputable section

example : average (fun _ : Empty → Bool => (1 : ℝ)) = 1 := by simp [average]

example : influence (fun x : Unit → Bool => if x () then (-1 : ℝ) else 1) () = 1 := by
  have h (x : Unit → Bool) : bitDiff () (fun y => if y () then (-1 : ℝ) else 1) x ^ 2 = 1 := by
    cases hx : x () <;> norm_num [bitDiff, bitFlip, hx]
  simp [influence, average, h]

example (j : Bool) : influence (fun _ : Bool → Bool => (1 : ℝ)) j = 0 := by
  simp [influence, average, bitDiff]

/- The last coordinate represents the empty suffix. -/
private def pairW (x : Bool × Bool × Unit) : ℝ := if x.1 = x.2.1 then 2 else 1
private def first (x : Bool × Bool × Unit) : ℝ := if x.1 then 1 else 0

example : ∀ x y, pairW x * pairW y ≤ pairW (x ⊓ y) * pairW (x ⊔ y) := by
  rintro ⟨a,b,⟨⟩⟩ ⟨c,d,⟨⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [pairW]

example : mean (prefixMass pairW)
      (fun z => branch pairW first true z - branch pairW first false z) = 0 ∧
    bitMean pairW first true - bitMean pairW first false = 1 / 3 := by
  norm_num [bitMean, prefixMass, sliceMass, branch, mean, Fintype.sum_bool, pairW, first]

/- If both the conditional crossing probability and the forced difference
equal the prefix bit, their product must be averaged before factoring. -/
example :
    (let c := fun z : Bool => if z then (1 : ℝ) else 0
     mean (fun _ => 1) c * mean (fun _ => 1) c < mean (fun _ => 1) (fun z => c z * c z)) := by
  norm_num [mean, Fintype.sum_bool]

private def flipAt (d : ℕ) (i : Fin 8) : Fin 8 :=
  ⟨(i.val ^^^ d) % 8, Nat.mod_lt _ (by decide)⟩

example :
    (crossing Fin.val (flipAt 4) 5).card = 6 ∧
    (crossing Fin.val (flipAt 2) 5).card = 2 ∧
    (crossing Fin.val (flipAt 1) 5).card = 2 ∧
    (crossing Fin.val (flipAt 1) 0).card = 0 ∧
    (crossing Fin.val (flipAt 1) 8).card = 0 := by decide

end
end PolymerGas.Review
