import PolymerGas.Cubical.Normal
import PolymerGas.Cubical.Periods

/-! Restrict the normal form to a degree and expand its seam term in probes. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {d L : ℕ} {R : Type} [CommRing R] {p : ℤ}

def extend (w : Cell d L p → R) (c : Cube d L) : R :=
  if h : (c.2.card : ℤ) = p then w ⟨c,h⟩ else 0

theorem extend_cell (w : Cell d L p → R) (c : Cell d L p) : extend w c.val = w c := by
  simp [extend, c.property]

theorem extend_closed_at [NeZero L] (w : Cell d L p → R) (c : Cube d L)
    (hw : ∀ h : (c.2.card : ℤ) = p+1, (torus R d L).d p w ⟨c,h⟩ = 0) :
    diff (extend w) c = 0 := by
  by_cases h : (c.2.card : ℤ) = p+1
  · have he := torus_d R p (extend w) (⟨c,h⟩ : Cell d L (p+1))
    have hfun : (fun a : (torus R d L).cell p => extend w a.val) = w := funext (extend_cell w)
    rw [hfun] at he
    exact he.symm.trans (hw h)
  · unfold diff
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ c.2
    · have hcard := Finset.card_erase_add_one hi
      have hn : ((c.2.erase i).card : ℤ) ≠ p := by omega
      simp [extend, face, hn]
    · simp [coeff, hi]

theorem extend_closed [NeZero L] (w : Cell d L p → R) (hw : (torus R d L).d p w = 0)
    (c : Cube d L) : diff (extend w) c = 0 :=
  extend_closed_at w c fun _ => by rw [hw]; rfl

theorem seam_restrict (c : Cube d L) :
    restrict c.2 c.1 = (fun _ => -1) ↔ onSeam c := by
  constructor
  · exact fun h i hi => congrFun h ⟨i,hi⟩
  · exact fun h => funext (fun i => h i.val i.property)

theorem normal_expansion (k : Finset (Fin d) → R) (c : Cell d L p) :
    normal k c.val =
      ∑ S : Directions d p, k S.val * probe R S.val (fun _ => -1) c.val := by
  let T : Directions d p := ⟨c.val.2, c.property⟩
  rw [Finset.sum_eq_single T]
  · change normal k c.val = k c.val.2 * probe R c.val.2 (fun _ => -1) c.val
    by_cases h : onSeam c.val <;> simp [normal, probe, seam_restrict, h]
  · intro S _ hn
    have hne : c.val.2 ≠ S.val := fun e => hn (Subtype.ext e.symm)
    simp [probe, hne]
  · simp

variable [NeZero L]

theorem cocycle_expansion (w : (torus R d L).Col (p+1))
    (hw : (torus R d L).d (p+1) w = 0) :
    ∃ (g : Cell d L p → R) (k : Directions d (p+1) → R),
      w = (torus R d L).d p g +
        ∑ S : Directions d (p+1), k S • (fun c : (torus R d L).cell (p+1) => probe R S.val (fun _ => -1) c.val) := by
  obtain ⟨g,k,h⟩ := normal_form (extend w) (extend_closed w hw)
  refine ⟨fun a => g a.val, fun S => k S.val, ?_⟩
  funext c
  have he := h c.val
  rw [extend_cell, normal_expansion] at he
  erw [Pi.add_apply, torus_d R p g c, Finset.sum_apply]
  exact he

theorem vanishes (z : ((torus R d L).presentation p).Cycle)
    (hz : periods R d L p (((torus R d L).presentation p).proj z) = 0)
    (w : (torus R d L).Col (p+1)) (hw : (torus R d L).d (p+1) w = 0) : w ⬝ᵥ z.val = 0 := by
  obtain ⟨g,k,rfl⟩ := cocycle_expansion w hw
  rw [add_dotProduct, Cellular.stokes, show (torus R d L).boundary p z.val = 0 from z.property,
    dotProduct_zero, zero_add, sum_dotProduct]
  apply Finset.sum_eq_zero
  intro S _
  rw [smul_dotProduct]
  have he : period R S (fun _ => -1) (((torus R d L).presentation p).proj z) = 0 := congrFun hz S
  unfold period at he
  rw [evaluate_proj] at he
  rw [he, smul_zero]

end
end PolymerGas.Cubical
