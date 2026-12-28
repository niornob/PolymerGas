import PolymerGas.Cluster.Expansion
import PolymerGas.Cluster.TwoSpecies

/-! The two-species family sum under the abstract activity inequality. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

theorem mixed_kp {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → α → Prop) (S : β → β → Prop) (w : α → ℂ) (v : β → ℂ) (p : α → β → ℂ)
    (hr : Symmetric R) (hs : Symmetric S) (ir : ∀ a, ¬ R a a) (is : ∀ b, ¬ S b b)
    [Fintype {s : Finset α // Gas.Good R s}] [Fintype {t : Finset β // Gas.Good S t}]
    (hp : ∀ i j, ‖p i j‖ ≤ 1) (a : α ⊕ β → ℝ)
    (hk : KP (Gas.zeta R S p) (Sum.elim w v) a) :
    let Z := ∑ s : {s : Finset α // Gas.Good R s}, ∑ t : {t : Finset β // Gas.Good S t},
      (∏ i ∈ s.val, w i) * (∏ j ∈ t.val, v j) * ∏ i ∈ s.val, ∏ j ∈ t.val, p i j
    Summable (logCoeff (Gas.zeta R S p) (Sum.elim w v)) ∧
    Complex.exp (clusterLog (Gas.zeta R S p) (Sum.elim w v)) = Z ∧ Z ≠ 0 := by
  obtain ⟨_,hl,he,hz,_⟩ := kp_expansion _ _ _ (mixed_symm R S p hr hs)
    (mixed_bound R S p hp) hk
  rw [mixed_families R S w v p hr hs ir is] at he hz
  exact ⟨hl,he,hz⟩

end
end PolymerGas.Cluster
