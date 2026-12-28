import PolymerGas.Percolation.Projection

namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

/-- The full next boundary, with rows restricted to closed plaquettes. -/
def closedRows : Matrix (OpenCells X p (fun i => !y i))
    (X.cell (p+1+1+1)) (ZMod N) :=
  fun i j => X.bd (p+1+1) i.val j

theorem range_closedRows :
    LinearMap.range (closedRows X p y).mulVecLin =
      LinearMap.range (projectBoundary X p y) := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨(X.bd (p+1+1)).mulVecLin x, ⟨x, rfl⟩⟩, ?_⟩
    ext i
    rfl
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx⟩ := b.property
    refine ⟨x, ?_⟩
    ext i
    calc
      ((closedRows X p y).mulVecLin x) i =
          (X.boundary (p+1+1) x) i.val := rfl
      _ = b.val i.val := by rw [hx]
      _ = (projectBoundary X p y b) i := rfl
      _ = f i := congrFun hb i

end
end PolymerGas.Gauge
