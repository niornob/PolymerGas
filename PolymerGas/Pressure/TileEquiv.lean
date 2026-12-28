import PolymerGas.Pressure.CutPoints

/-! If the side divides L there is no remaining strip. The cell relabeling
retains every orientation, even when the degree has no cells. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L]
variable [NeZero l] {n : ℤ}

def fitVertex (k : BoxIndex d L l) (x : Vertex d l) : Vertex d L :=
  boxPoint (a := 0) k (fun t => ⟨(x t).val,(x t).val_lt⟩)

def fitCell (u : BoxIndex d L l × Cell d l n) : Cell d L n :=
  ⟨(fitVertex u.1 u.2.val.1,u.2.val.2),u.2.property⟩

omit [NeZero L] in
theorem fit_injective : Function.Injective (fitCell (d := d) (L := L) (l := l) (n := n)) := by
  intro u v h
  have he := congrArg (fun c : Cell d L n => c.val.1) h
  change fitVertex _ _ = fitVertex _ _ at he
  unfold fitVertex at he
  obtain ⟨hk,hi⟩ := box_unique he
  refine Prod.ext hk (Subtype.ext (Prod.ext (funext fun j => ?_)
    (congrArg (fun c : Cell d L n => c.val.2) h)))
  exact ZMod.val_injective l (congrArg Fin.val (congrFun hi j))

def tileEquiv (d : ℕ) {L l : ℕ} [NeZero L] [NeZero l] (hl : l ∣ L) (p : ℕ) :
    BoxIndex d L l × Cell d l p ≃ Cell d L p :=
  Equiv.ofBijective fitCell (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fit_injective,?_⟩
    rw [Fintype.card_prod,card_cell,card_cell]
    have he : Fintype.card (BoxIndex d L l) = (L/l)^d := by simp [BoxIndex]
    rw [he,← mul_assoc,← mul_pow,Nat.div_mul_cancel hl])

end
end PolymerGas.Pressure
