import PolymerGas.Cubical.Grid

/-! A primal p-cochain is a dual chain of dimension D − p. The physical dual incidence already includes its orientation. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {p q : ℤ}

def mate (N : ℕ) (h : p + q = D) :
    (torus (ZMod N) D L).cell p ≃ (dualGrid (ZMod N) D L).cell q :=
  Equiv.trans (show Cell D L p ≃ Cell D L q from
    { toFun := fun a => ⟨partner a.val, by
        change ((a.val.2ᶜ : Finset (Fin D)).card : ℤ) = q
        rw [compl_degree,a.property]
        omega⟩
      invFun := fun a => ⟨inversePartner a.val, by
        change ((a.val.2ᶜ : Finset (Fin D)).card : ℤ) = p
        rw [compl_degree,a.property]
        omega⟩
      left_inv := fun a => Subtype.ext (inverse_partner a.val)
      right_inv := fun a => Subtype.ext (partner_inverse a.val) })
    (gridCell (ZMod N) D L q)

theorem mate_coord (h : p + q = D) (a : (torus (ZMod N) D L).cell p) :
    ((orientedGrid (ZMod N) D L).coord q (mate N h a)).val = partner a.val := rfl

theorem mate_entry (h : p + (q+1) = D) (a : (torus (ZMod N) D L).cell p)
    (b : (torus (ZMod N) D L).cell (p+1)) :
    (dualGrid (ZMod N) D L).bd q (mate N (p := p+1) (q := q) (by omega) b)
      (mate N h a) = (torus (ZMod N) D L).bd p a b := by
  unfold mate
  simp only [Equiv.trans_apply]
  rw [grid_entry]
  exact dual_incidence (ZMod N) a.val b.val

def reverseCol (h : p+q = D) (x : (torus (ZMod N) D L).Col p) :
    (dualGrid (ZMod N) D L).Col q := fun c => x ((mate N h).symm c)

theorem reverse_at (h : p+q = D) (x : (torus (ZMod N) D L).Col p)
    (a : (torus (ZMod N) D L).cell p) :
    reverseCol h x (mate N h a) = x a := by
  rw [reverseCol,Equiv.symm_apply_apply]

theorem reverse_boundary (h : p+(q+1) = D) (x : (torus (ZMod N) D L).Col p)
    (b : (torus (ZMod N) D L).cell (p+1)) :
    (dualGrid (ZMod N) D L).boundary q (reverseCol h x)
      (mate N (p := p+1) (q := q) (by omega) b) = (torus (ZMod N) D L).d p x b := by
  rw [Cellular.boundary_apply,Cellular.d_apply]
  symm
  apply Fintype.sum_equiv (mate N h)
  intro a
  rw [mate_entry,reverse_at]

end
end PolymerGas.Point
