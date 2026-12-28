import PolymerGas.Duality.Addresses

/-! Local fillings in the original paired dual coordinates. The support
is tested on oriented cells, using the incoming slab convention. -/
namespace PolymerGas.Duality
open Spacetime
noncomputable section

variable {N d L M m : ℕ} [NeZero N] [NeZero L] [NeZero M] [NeZero m]
    {X : Cellular (ZMod N)} (Y : Dual X) (G : Cubical.Grid (physical Y d) d L)
    (T : Cubical.TimeBlocks M m) (p q : ℤ) (h : p+1+(q+1)+1 = d)

def pairedSize (z : (productDual X M).Col (p+1)) : ℕ :=
  G.size T true (aligned Y d M (p+1) (q+1) h z)

theorem paired_filling (z : (productDual X M).Col (p+1))
    (hz : (productDual X M).boundary (p+1) z = 0) (hne : z ≠ 0)
    (hc : (pairedContact Y d M (p+1) (q+1) h G T).Connected z)
    (hs : 8 * pairedSize Y G T p q h z < L) (hp : 0 < q+1+1)
    (ht : 1 < q+1+1 ∨ 2 * pairedSize Y G T p q h z + 2 < m) :
    ∃ (B : Cubical.Box d L) (W : Cubical.Window m) (y : (productDual X M).Col p),
      (∀ j, (B j).width = 2 * pairedSize Y G T p q h z + 2) ∧
      Cubical.blockCount W ≤ 2 * pairedSize Y G T p q h z + 2 ∧
      Cubical.Supported (G.zone T true B W (q+1) ∘ alignedCell Y d M (p+1) (q+1) h) z ∧
      Cubical.Supported (G.zone T true B W (q+1+1) ∘
        alignedCell Y d M p (q+1+1) (by omega)) y ∧
      (productDual X M).boundary p y = z := by
  let e := aligned Y d M (p+1) (q+1) h
  have he : (product (physical Y d) M).boundary q (e z) = 0 := by
    unfold e
    rw [aligned_boundary Y d M (p+1) q (by omega),hz,map_zero]
  let a : G.BlockPolymer T true q := ⟨e z, he,
    (e.map_ne_zero_iff.mpr hne),aligned_connected Y d M _ _ h G T z hc⟩
  obtain ⟨B,W,w,hw,hb,hx,hy,heq⟩ := G.small_filling T true a hs hp ht
  obtain ⟨y,rfl⟩ := (aligned Y d M p (q+1+1) (by omega)).surjective w
  refine ⟨B,W,y,hw,hb,(paired_support Y d M _ _ h z _).mp hx,
    (paired_support Y d M p (q+1+1) (by omega) y _).mp hy,?_⟩
  apply e.injective
  exact (aligned_boundary Y d M p (q+1) (by omega) y).symm.trans heq

end
end PolymerGas.Duality
