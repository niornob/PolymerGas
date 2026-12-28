import PolymerGas.Cubical.DualWinding

/-! Flat configurations are distinguished up to coboundaries by evaluation
on the coordinate sheets. Represent every label by wrapping seams. -/

namespace PolymerGas.Cubical
open Matrix
noncomputable section

variable {R : Type} [CommRing R] {d L : ℕ} [NeZero L] {p : ℤ}

def readout (w : (torus R d L).Col (p+1)) (S : Directions d (p+1)) : R :=
  w ⬝ᵥ sheet R S (0 : Vertex d L)

def representative (L : ℕ) [NeZero L] (v : Directions d (p+1) → R) :
    (torus R d L).Col (p+1) :=
  ∑ S, v S • (fun c : (torus R d L).cell (p+1) => probe R S.val (fun _ => -1) c.val)

theorem representative_closed (L : ℕ) [NeZero L] (v : Directions d (p+1) → R) :
    (torus R d L).d (p+1) (representative L v) = 0 := by
  rw [representative, map_sum]
  apply Finset.sum_eq_zero
  intro S _
  rw [map_smul]
  have h : (torus R d L).d (p+1)
      (fun a => probe R S.val (fun _ => -1) a.val) = 0 := by
    funext c
    rw [torus_d]
    exact probe_closed R S.val _ _
  rw [h, smul_zero]

theorem readout_representative (L : ℕ) [NeZero L] (v : Directions d (p+1) → R) :
    readout (representative L v) = v := by
  funext T
  rw [readout, representative, sum_dotProduct]
  have h (S : Directions d (p+1)) :
      (fun c : (torus R d L).cell (p+1) => probe R S.val (fun _ => -1) c.val) ⬝ᵥ
          sheet R T (0 : Vertex d L) = if T = S then 1 else 0 := probe_sheet R S T _ _
  simp [smul_dotProduct, h]

theorem readout_add (w : (torus R d L).Col (p+1)) (g : (torus R d L).Col p) :
    readout (w + (torus R d L).d p g) = readout w := by
  funext S
  rw [readout, readout, add_dotProduct, Cellular.stokes, sheet_cycle, dotProduct_zero, add_zero]

theorem flat_rep (w : (torus R d L).Col (p+1)) (hw : (torus R d L).d (p+1) w = 0) :
    ∃ g, w = representative L (readout w) + (torus R d L).d p g := by
  obtain ⟨g,k,he⟩ := cocycle_expansion w hw
  change w = (torus R d L).d p g + representative L k at he
  rw [add_comm _ (representative L k)] at he
  exact ⟨g, by rw [he, readout_add, readout_representative]⟩

end
end PolymerGas.Cubical
