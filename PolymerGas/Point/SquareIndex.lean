import PolymerGas.Point.DoublePair
import PolymerGas.Point.SquareEncodeAdd

/-! On propagating profiles the two local trace equations exactly prescribe the marked history sums. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

omit [NeZero N] in
theorem square_fits (z : Profile N 2 L) (hz : Propagates z) (u : ZMod M → Layer (torus (ZMod N) 2 L))
    (p : FacePowers (torus (ZMod N) 2 L) M) :
    DoubleFits (torus (ZMod N) 2 L) (squareEncode z) (u,p) ↔
      charge (torus (ZMod N) 2 L) u = z.vertex ∧ active (torus (ZMod N) 2 L) u = z.links ∧
      faceCharge (torus (ZMod N) 2 L) p = z.tile ∧ Balanced (torus (ZMod N) 2 L) u p := by
  have he : edgesOf (torus (ZMod N) 2 L) (squareEncode z) = z.links := encode_edges _ _ _ _ _
  rw [DoubleFits,fits_iff,square_encode_powers z hz,he]
  change ((xi (torus (ZMod N) 2 L) u,nu (torus (ZMod N) 2 L) u) =
      ((torus (ZMod N) 2 L).d 0 z.vertex,(torus (ZMod N) 2 L).boundary (0+1) z.tile) ∧
    charge (torus (ZMod N) 2 L) u = z.vertex ∧ active (torus (ZMod N) 2 L) u = z.links) ∧
      faceCharge (torus (ZMod N) 2 L) p = z.tile ↔ _
  constructor
  · rintro ⟨⟨he,hc,ha⟩,hp⟩
    refine ⟨hc,ha,hp,?_⟩
    rw [Balanced,hc,hp]
    exact Prod.mk.inj he
  · rintro ⟨hc,ha,hp,h⟩
    rw [Balanced,hc,hp] at h
    exact ⟨⟨Prod.ext h.1 h.2,hc,ha⟩,hp⟩

theorem square_index (z : Profile N 2 L) (hz : Propagates z) :
    squareWeight β J K g f M z = doubleSum (torus (ZMod N) 2 L) β J K g f M (squareEncode z) := by
  rw [squareWeight,doubleGrouped,doubleSum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
  unfold doubleEntry doubleFixed
  simp only [square_fits M z hz]

end
end PolymerGas.Point
