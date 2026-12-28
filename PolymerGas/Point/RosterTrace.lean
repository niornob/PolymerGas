import PolymerGas.Point.Flatten
import PolymerGas.Point.FamilyValue

/-! The normalized trace as an unrestricted finite sum with zero weight on forbidden contacts. -/

namespace PolymerGas.Point
open Gas Cubical Quantum
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]

theorem sum_by_image {I J : Type} [Fintype I] (f : I → J) (u : I → ℂ) (v : J → ℂ)
    (s : Finset J) (hf : Function.Injective f) (hm : ∀ i, f i ∈ s)
    (hs : ∀ j ∈ s, ∃ i, f i = j) (he : ∀ i, u i = v (f i)) :
    (∑ i, u i) = ∑ j ∈ s, v j := by
  refine Finset.sum_bij (fun i _ => f i) (fun i _ => hm i)
    (fun _ _ _ _ h => hf h) ?_ (fun i _ => he i)
  intro j hj
  obtain ⟨i,hi⟩ := hs j hj
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem roster_sum (z : TorusField N D L → ℂ) :
    (∑ s : TorusFamily N D L, (∏ i ∈ s.val.val, z i.val) * phase (Contact.assemble s.val).val) =
      ∑ u ∈ (roster N D L).powerset, familyValue z u := by
  let R := (roster N D L).powerset.filter Separated
  have he : (∑ u ∈ R, familyValue z u) =
      ∑ u ∈ (roster N D L).powerset, familyValue z u := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u hu hn
    exact if_neg (fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩))
  rw [← he]
  refine sum_by_image flatten _ _ R flatten_injective ?_ ?_ ?_
  · intro s
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (flatten_subset s),flatten_separated s⟩
  · intro u hu
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hu
    exact flatten_onto _ (Finset.mem_powerset.mp hs) hd
  · intro s
    rw [familyValue,if_pos (flatten_separated s),flatten,
      Finset.prod_image (fun _ _ _ _ h => Subtype.ext h),
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rfl

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def localWeight (x : TorusField N D L) :=
  fieldWeight (torus (ZMod N) D L) β J K g f M x

def normalizedPoint := Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) / pointFactor (torus (ZMod N) D L) β J K

theorem roster_trace (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    normalizedPoint β J K g f M =
      ∑ u ∈ (roster N D L).powerset, familyValue (localWeight β J K g f M) u := by
  exact (component_trace (torus (ZMod N) D L) β J K g f M hb hj (spatial_local N D L)).trans
    (roster_sum _)

end
end PolymerGas.Point
