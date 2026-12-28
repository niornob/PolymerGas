import PolymerGas.Percolation.MiddlePair
import PolymerGas.Percolation.RestrictedMatrix
import PolymerGas.Percolation.Image
import PolymerGas.Percolation.Columns

/-! The two complementary images have dimensions summing to the
ambient Betti number. Only the middle pairing and its inverse are used. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section
variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)

def imageDim (y : OpenSet X p) := Module.finrank (ZMod N) (image X p y)
def ambientDim := Module.finrank (ZMod N) (X.presentation (p+1)).H

theorem imageDim_zero (y : OpenSet X p) :
    imageDim X p y = 0 ↔ image X p y = ⊥ := by
  letI : Finite (X.presentation (p+1)).Cycle := by
    change Finite ↥(LinearMap.ker (X.boundary (p+1)))
    infer_instance
  letI : Finite (X.presentation (p+1)).H :=
    Finite.of_surjective _ (X.presentation (p+1)).proj_surj
  exact Submodule.finrank_eq_zero

theorem imageDim_full (y : OpenSet X p) :
    imageDim X p y = ambientDim X p ↔ image X p y = ⊤ := by
  letI : Finite (X.presentation (p+1)).Cycle := by
    change Finite ↥(LinearMap.ker (X.boundary (p+1)))
    infer_instance
  letI : Finite (X.presentation (p+1)).H :=
    Finite.of_surjective _ (X.presentation (p+1)).proj_surj
  constructor
  · exact Submodule.eq_top_of_finrank_eq
  · intro h
    rw [imageDim,h,finrank_top]
    rfl

theorem openRank_top :
    openRank X p ⊤ = Module.finrank (ZMod N) (LinearMap.range (X.boundary (p+1))) := by
  have he : LinearMap.range (openBoundary X p ⊤) = LinearMap.range (X.boundary (p+1)) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,extend_boundary X p ⊤ v⟩
    · rintro ⟨v,rfl⟩
      let u : OpenCells X p ⊤ → ZMod N := fun i => v i.val
      have hu : extend X p ⊤ u = v := funext fun i => extend_at X p ⊤ u ⟨i,rfl⟩
      exact ⟨u, by rw [← extend_boundary,hu]⟩
  unfold openRank
  rw [he]

theorem openRank_bot : openRank X p ⊥ = 0 := by
  haveI : IsEmpty (OpenCells X p ⊥) := ⟨fun c => by simpa using c.property⟩
  have h := (columnSpace_eq_range X p ⊥).symm.trans (columnSpace_eq_bot_of_isEmpty X p ⊥)
  unfold openRank
  rw [h, finrank_bot]

namespace MiddlePair
variable {X p} (P : MiddlePair X p)
theorem projected_rank (y : OpenSet X p) :
    Module.finrank (ZMod N) (LinearMap.range (projectBoundary X p y)) =
      openRank X p (P.star y) := by
  rw [← range_closedRows]
  let B := Matrix.of fun i (c : OpenCells X p (P.star y)) => X.bd (p+1) i c.val
  exact Percolation.rank_signed_transpose (closedRows X p y) B (P.selected y) P.outer
    (fun i => P.a i.val) P.b (fun i => P.aa i.val) P.bb (fun i j => P.inc i.val j)

theorem balance (y : OpenSet X p) :
    imageDim X p y + openRank X p y + openRank X p ⊤ =
      openCount X p y + openRank X p (P.star y) := by
  rw [imageDim, openRank_top, ← P.full_rank, ← P.projected_rank]
  exact image_rank_balance X p y

include P in
theorem cell_count :
    Fintype.card (X.cell (p+1+1)) = 2 * openRank X p ⊤ + ambientDim X p := by
  have h := P.balance ⊤
  have he : P.star ⊤ = ⊥ := by funext i; rfl
  have ht := (imageDim_full X p ⊤).mpr (image_top X p)
  have hc : openCount X p ⊤ = Fintype.card (X.cell (p+1+1)) := by simp [openCount]
  rw [he, openRank_bot, ht, hc] at h
  omega

theorem complementary (Q : MiddlePair X p) (hq : Q.star = P.star.symm) (y : OpenSet X p) :
    imageDim X p y + imageDim X p (P.star y) = ambientDim X p := by
  have ha := P.balance y
  have hb := Q.balance (P.star y)
  rw [hq, Equiv.symm_apply_apply] at hb
  have hc := P.count_star y
  have hd := P.cell_count
  omega

theorem full_iff (Q : MiddlePair X p) (hq : Q.star = P.star.symm) (y : OpenSet X p) :
    image X p y = ⊤ ↔ image X p (P.star y) = ⊥ := by
  rw [← imageDim_full, ← imageDim_zero]
  have := P.complementary Q hq y
  omega

end MiddlePair
end
end PolymerGas.Gauge
