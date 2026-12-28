import PolymerGas.Geometry.SliceBoundary

/-! Place a spatial chain at time zero and repeat a thermal chain
on every slab. Both projections recover the inputs exactly. -/
namespace PolymerGas.Spacetime
open Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (M : ℕ)

theorem col_ext {z w : Col X p M}
    (hh : ∀ i, hor X p z i = hor X p w i) (hv : ∀ i, vert X p z i = vert X p w i) :
    z = w := by
  funext c
  rcases c with ⟨i,b⟩ | ⟨i,a⟩
  · exact congrFun (hh i) b
  · exact congrFun (hv i) a

def joinChain (h : X.Col (p+1)) (v : X.Col p) : Col X p M :=
  levels X p (fun i => if i = 0 then h else 0) (fun _ => v)

theorem join_hor (h : X.Col (p+1)) (v : X.Col p) (i : ZMod M) :
    hor X p (joinChain X p M h v) i = if i = 0 then h else 0 := rfl

theorem join_vert (h : X.Col (p+1)) (v : X.Col p) (i : ZMod M) :
    vert X p (joinChain X p M h v) i = v := rfl

theorem join_zero : joinChain X p M 0 0 = 0 := by
  apply col_ext X p M
  · intro i
    rw [join_hor,ite_self]
    rfl
  · intro i; rfl

variable [NeZero M]

theorem join_collapse (h : X.Col (p+1)) (v : X.Col p) :
    collapse X p (joinChain X p M h v) = h := by
  simp [collapse, join_hor]

theorem join_boundary (h : X.Col (p+1+1)) (v : X.Col (p+1)) :
    (product X M).boundary p (joinChain X (p+1) M h v) =
      joinChain X p M (X.boundary (p+1) h) (X.boundary p v) := by
  apply col_ext X p M
  · intro i
    rw [boundary_hor, join_hor, join_hor, join_vert, join_vert, sub_self, smul_zero, add_zero]
    split <;> simp
  · intro i
    rw [boundary_vert, join_vert, join_vert]

end
end PolymerGas.Spacetime
