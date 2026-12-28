import PolymerGas.Cluster.Mixed
import PolymerGas.Cluster.Partition

/-! Identification with the mixed gas of Proposition 3.3. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
    (R : α → α → Prop) (S : β → β → Prop) (w : α → ℂ) (v : β → ℂ) (p : α → β → ℂ)

theorem mixed_partition :
    partition (Gas.zeta R S p) (Sum.elim w v) =
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * ∑ u, Gas.tupleTerm R S w v p n u := by
  simp only [partition, partitionCoeff, allSum, allWeight, mixed_factor]

theorem mixed_families [DecidableEq α] [DecidableEq β]
    (hr : Symmetric R) (hs : Symmetric S) (ir : ∀ a, ¬ R a a) (is : ∀ b, ¬ S b b)
    [Fintype {s : Finset α // Gas.Good R s}] [Fintype {t : Finset β // Gas.Good S t}] :
    partition (Gas.zeta R S p) (Sum.elim w v) =
      ∑ s : {s : Finset α // Gas.Good R s}, ∑ t : {t : Finset β // Gas.Good S t},
        (∏ a ∈ s.val, w a) * (∏ b ∈ t.val, v b) * ∏ a ∈ s.val, ∏ b ∈ t.val, p a b := by
  rw [mixed_partition]
  exact (Gas.mixed_ordered R S w v p hr hs ir is).symm

end
end PolymerGas.Cluster
