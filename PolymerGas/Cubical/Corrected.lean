import PolymerGas.Cubical.SpatialLocal

/-! The sum of the chosen local fillings leaves exactly the components
above the threshold. This is the chain identity before acting with Paulis. -/
namespace PolymerGas.Cubical.Grid
open Gas.Contact
noncomputable section

variable {N d L : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X d L) {p : ℤ}

def totalCorrection (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (x : Cycle (X.bd p)) :
    X.Col (p+1+1) :=
  ∑ z ∈ (decompose (G.rows p) x).val, G.correction hp t hL z

theorem residual (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (x : Cycle (X.bd p)) :
    x.val - X.boundary (p+1) (G.totalCorrection hp t hL x) =
      ∑ z ∈ (decompose (G.rows p) x).val, if t < (sites z.val).card then z.val else 0 := by
  have hx : ∑ z ∈ (decompose (G.rows p) x).val, z.val = x.val :=
    congrArg Subtype.val (assemble_decompose (G.rows p) x)
  rw [totalCorrection, map_sum]
  conv_lhs => lhs; rw [← hx]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hn : t < (sites z.val).card
  · rw [if_pos hn,G.correction_large hp t hL z hn,map_zero,sub_zero]
  · obtain ⟨_,_,_,_,he⟩ := G.correction_small hp t hL z (le_of_not_gt hn)
    rw [if_neg hn,he,sub_self]

theorem correct_all (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (x : Cycle (X.bd p))
    (hs : ∀ z ∈ (decompose (G.rows p) x).val, (sites z.val).card ≤ t) :
    X.boundary (p+1) (G.totalCorrection hp t hL x) = x.val := by
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [G.residual]
  exact Finset.sum_eq_zero fun z hz => if_neg (not_lt.mpr (hs z hz))

end
end PolymerGas.Cubical.Grid
