import PolymerGas.Thermal.Visible

/-! On a compatible family the complement of the component event is
multiplicative. It is implemented by zeroing individual witness activities. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L]
    {X : Cellular (ZMod N)} {p : ℤ} (G : Grid X D L) (T : TimeBlocks M m)
    (d : Bool) (r : ℕ) (z : Spacetime.Col X (p+1) M → ℂ)

def avoid (x : Spacetime.Col X (p+1) M) :=
  if Witness G d r x then 0 else z x

variable (s : Full G T d p)

def Seen := ∃ x ∈ visibleRoster G T d r s, Witness G d r x

theorem seen_size (hs : Seen G T d r s) (hg : Function.Injective (G.coord (p+1)))
    (hp : 0 < p+1+1) :
    ∃ x ∈ roster s, r ≤ 2 * (p+1+1).toNat * (roots G T d x).card := by
  obtain ⟨x, hx, hw⟩ := hs
  exact ⟨x, (Finset.mem_filter.mp hx).1, witness_size G T d r hg hp x hw⟩

theorem avoid_product (hg : Function.Injective (G.coord (p+1))) (hp : 0 < p+1+1) :
    (∏ x ∈ roster s, avoid G d r z x) =
      if Seen G T d r s then 0 else ∏ x ∈ roster s, z x := by
  split
  · next hs =>
    obtain ⟨x,hx,hw⟩ := hs
    exact Finset.prod_eq_zero (Finset.mem_filter.mp hx).1 (if_pos hw)
  · next hn =>
    refine Finset.prod_congr rfl fun x hx => if_neg fun hw => hn ?_
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,Or.inr (witness_size G T d r hg hp x hw)⟩,hw⟩

end
end PolymerGas.Thermal
