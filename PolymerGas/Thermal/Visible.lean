import PolymerGas.Thermal.Component
import PolymerGas.Thermal.VerticalCount
import PolymerGas.Activity.Split

/-! The cutoff is an inclusive disjunction in natural numbers. It retains
exactly the labels at or above the smaller of the two rational thresholds. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L]
    {X : Cellular (ZMod N)} {p : ℤ} (G : Grid X D L) (T : TimeBlocks M m)
    (d : Bool) (r : ℕ)

def cutCell (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) (d : Bool)
    (a : X.cell (p+1)) : Spacetime.Cell X (p+1) M :=
  .inr ((if d then 0-1 else 0), a)

def onCut (x : Spacetime.Col X (p+1) M) : X.Col (p+1) := x ∘ cutCell X p M d

def Witness (x : Spacetime.Col X (p+1) M) :=
  HasComponent (G.touch (p+1)) r (onCut d x)

def Visible (x : Spacetime.Col X (p+1) M) :=
  L ≤ 8 * (roots G T d x).card ∨ r ≤ 2 * (p+1+1).toNat * (roots G T d x).card

variable (hg : Function.Injective (G.coord (p+1))) (hp : 0 < p+1+1)
    (x : Spacetime.Col X (p+1) M)

omit [NeZero L] [NeZero m] in
theorem cut_meet (a b : X.cell (p+1)) (h : (G.touch (p+1)).meet a b) :
    (G.fineContact T d (p+1)).meet (cutCell X p M d a) (cutCell X p M d b) :=
  ⟨.inl rfl,h⟩

include hg hp in
theorem cut_size : (sites (onCut d x)).card ≤ 2 * (p+1+1).toNat * (roots G T d x).card := by
  apply le_trans _ (vertical_count (G.history T d x) hp)
  apply Finset.card_le_card_of_injOn (fun a => G.address T d (cutCell X p M d a))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(mem_sites _).mpr ((G.history_ne T d x _).mpr
      ⟨cutCell X p M d a, (mem_sites a).mp ha, rfl⟩), fun hf => hf⟩
  · intro a _ b _ he
    exact hg (Prod.mk.inj (Sum.inr.inj he)).2

include hg hp in
theorem witness_size (hx : Witness G d r x) :
    r ≤ 2 * (p+1+1).toNat * (roots G T d x).card :=
  (component_size _ _ hx).trans (cut_size G T d hg hp x)

variable (s : Full G T d p)

def visibleRoster := (roster s).filter (Visible G T d r)

include hg hp in
theorem witness_roster :
    Witness G d r (Contact.assemble s).val ↔
      ∃ x ∈ visibleRoster G T d r s, Witness G d r x := by
  unfold Witness onCut visibleRoster roster
  rw [component_assemble _ _ _ (cut_meet G T d) s]
  constructor
  · rintro ⟨a, ha, hw⟩
    exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      Or.inr (witness_size G T d r hg hp a.val hw)⟩, hw⟩
  · rintro ⟨x, hx, hw⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    exact ⟨a, ha, hw⟩

include hg hp in
theorem witness_determined (s' : Full G T d p)
    (he : visibleRoster G T d r s = visibleRoster G T d r s') :
    Witness G d r (Contact.assemble s).val ↔ Witness G d r (Contact.assemble s').val := by
  rw [witness_roster G T d r hg hp s, witness_roster G T d r hg hp s', he]

end
end PolymerGas.Thermal
