import PolymerGas.Thermal.MatchBand

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Matrix

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}

namespace ChainMatch

theorem product_eq (h : ChainMatch C d r c z w) (hr : 2*r < b)
    (F : Spacetime.Cell X p (B*a) → R → ℂ) (f : Spacetime.Cell X p (b*a) → R → ℂ)
    (he : ∀ i, F i = f (C.cellMap i)) (h₀ : ∀ i, f i 0 = 1) :
    (∏ i, F i (z i)) = ∏ j, f j (w j) := by
  have aux {I : Type} [Fintype I] (u : I → R) (v : I → R → ℂ) (hv : ∀ i, v i 0 = 1) :
      (∏ i, v i (u i)) = ∏ i ∈ sites u, v i (u i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [mem_sites,not_not] at hi
    rw [hi,hv]
  rw [aux z F (by intro i; rw [he,h₀]),aux w f h₀]
  apply Finset.prod_bij (fun i _ => C.cellMap i)
  · simpa only [mem_sites] using h.occupied
  · intro i hi j hj he'
    exact h.injective hr i j ((mem_sites i).mp hi) ((mem_sites j).mp hj) he'
  · intro j hj
    obtain ⟨i,hi,he⟩ := h.onto j ((mem_sites j).mp hj)
    exact ⟨i,(mem_sites i).mpr hi,he⟩
  · intro i hi
    rw [he,h.value i ((mem_sites i).mp hi)]

theorem dot_eq (h : ChainMatch C d r c z w) {s : ℕ}
    {u : Spacetime.Col X p (B*a)} {v : Spacetime.Col X p (b*a)}
    (h' : ChainMatch C d s c u v) (hr : 2*s < b) (hs : s+r < b) :
    z ⬝ᵥ u = w ⬝ᵥ v := by
  have aux {I : Type} [Fintype I] (x y : I → R) :
      x ⬝ᵥ y = ∑ i ∈ sites y, x i * y i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [mem_sites,not_not] at hi
    rw [hi,mul_zero]
  rw [aux,aux]
  apply Finset.sum_bij (fun i _ => C.cellMap i)
  · simpa only [mem_sites] using h'.occupied
  · intro i hi j hj he'
    exact h'.injective hr i j ((mem_sites i).mp hi) ((mem_sites j).mp hj) he'
  · intro j hj
    obtain ⟨i,hi,he⟩ := h'.onto j ((mem_sites j).mp hj)
    exact ⟨i,(mem_sites i).mpr hi,he⟩
  · intro i hi
    rw [mem_sites] at hi
    rw [h'.value i hi,h.agree hs (h'.band i hi)]

end ChainMatch

end
end PolymerGas.Thermal
