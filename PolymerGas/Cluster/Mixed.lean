import PolymerGas.Gas.Mixed

namespace PolymerGas.Cluster

open PolymerGas.Gas

variable {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
  (p : α → β → ℂ)

theorem mixed_symm (hr : Symmetric R) (hs : Symmetric S) (x y : α ⊕ β) :
    Gas.zeta R S p x y = Gas.zeta R S p y x := by
  cases x with
  | inl a => cases y with
    | inl b => simp only [Gas.zeta]; congr 1; exact propext ⟨fun h => hr h, fun h => hr h⟩
    | inr b => rfl
  | inr a => cases y with
    | inl b => rfl
    | inr b => simp only [Gas.zeta]; congr 1; exact propext ⟨fun h => hs h, fun h => hs h⟩

theorem mixed_diag (ir : ∀ a, ¬ R a a) (is : ∀ b, ¬ S b b) (x : α ⊕ β) :
    Gas.zeta R S p x x = -1 := by
  cases x <;> simp [Gas.zeta, ir, is]

theorem mixed_bound (hp : ∀ a b, ‖p a b‖ ≤ 1) (x y : α ⊕ β) :
    ‖1 + Gas.zeta R S p x y‖ ≤ 1 := by
  cases x <;> cases y
  · simp only [Gas.zeta]
    split <;> simp_all
  · simpa [Gas.zeta] using hp _ _
  · simpa [Gas.zeta] using hp _ _
  · simp only [Gas.zeta]
    split <;> simp_all

end PolymerGas.Cluster
