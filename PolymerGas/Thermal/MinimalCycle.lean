import PolymerGas.Thermal.SpatialWinding

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} {X : Cellular (ZMod N)} {p : ℤ}
    {G : Contact (X.cell (p+1))} {x : X.Col (p+1)}

/-- Splitting a smallest nonbounding cycle would give two strictly
smaller cycles. If both bound, their sum bounds over any modulus. -/
theorem minimal_connected (hl : G.LocalRows (X.bd p)) (hx : X.boundary p x = 0)
    (hn : ¬ ∃ f, X.boundary (p+1) f = x)
    (hm : ∀ y, X.boundary p y = 0 → (sites y).card < (sites x).card →
      ∃ f, X.boundary (p+1) f = y) : G.Connected x := by
  intro i j hi hj
  by_contra h
  let y := G.piece x i
  have hy : X.boundary p y = 0 := Contact.piece_cycle hl ⟨x,hx⟩ i
  have hs : sites y ⊆ sites x :=
    fun k hk => (mem_sites _).mpr (Contact.piece_ne.mp ((mem_sites _).mp hk)).2
  have hlt : (sites y).card < (sites x).card := by
    apply Finset.card_lt_card
    exact ⟨hs,fun he => h (Contact.piece_ne.mp
      ((mem_sites _).mp (he ((mem_sites _).mpr hj)))).1⟩
  have ht : sites (x-y) ⊆ sites x := by
    intro k hk
    rw [mem_sites] at hk ⊢
    intro he
    have hz : y k = 0 := by
      by_contra hz
      exact (Contact.piece_ne.mp hz).2 he
    exact hk (by simp [he,hz])
  have hlt' : (sites (x-y)).card < (sites x).card := by
    apply Finset.card_lt_card
    refine ⟨ht,fun he => (mem_sites _).mp (he ((mem_sites _).mpr hi)) ?_⟩
    exact sub_eq_zero.mpr (G.piece_self x i).symm
  obtain ⟨f,hf⟩ := hm y hy hlt
  obtain ⟨g,hg⟩ := hm (x-y) (by rw [map_sub,hx,hy,sub_zero]) hlt'
  exact hn ⟨g+f,by rw [map_add,hg,hf,sub_add_cancel]⟩

end
end PolymerGas.Thermal
