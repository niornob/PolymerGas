import PolymerGas.Cubical.Boundary
import PolymerGas.Geometry.Homology

/-! A coordinate torus fixes the inactive coordinates. Its dual test
fixes the active coordinates and reads the coefficient above that point. -/

namespace PolymerGas.Cubical
open Matrix
noncomputable section

variable {d L : ℕ} {p : ℤ}

abbrev Directions (d : ℕ) (p : ℤ) := {S : Finset (Fin d) // (S.card : ℤ) = p}

def embed (S : Finset (Fin d)) (y : Vertex d L) (x : S → ZMod L) : Vertex d L :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else y i

def restrict (S : Finset (Fin d)) (v : Vertex d L) : S → ZMod L :=
  fun i => v i.val

theorem restrict_embed (S : Finset (Fin d)) (y : Vertex d L) (x : S → ZMod L) :
    restrict S (embed S y x) = x := by
  funext i
  simp [restrict, embed, i.property]

def tile (S : Directions d p) (y : Vertex d L) (x : S.val → ZMod L) : Cell d L p :=
  ⟨(embed S.val y x, S.val), S.property⟩

theorem tile_injective (S : Directions d p) (y : Vertex d L) :
    Function.Injective (tile S y) := by
  intro x z he
  have h := congrArg (fun c : Cell d L p => restrict S.val c.val.1) he
  simpa only [tile, restrict_embed] using h

theorem face_tile (S : Directions d p) (y : Vertex d L) (x : S.val → ZMod L) (i : S.val) :
    face (tile S y x).val i.val 1 =
      face (tile S y (x + Pi.single i 1)).val i.val 0 := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j ∈ S.val
  · have he : (⟨j,h⟩ : S.val) = i ↔ j = i.val := Subtype.ext_iff
    simp [face, tile, embed, h, Pi.single_apply, he]
  · have hn : j ≠ i.val := fun e => h (e.symm ▸ i.property)
    simp [face, tile, embed, h, hn]

variable (R : Type) [CommRing R]

def probe (S : Finset (Fin d)) (x : S → ZMod L) (c : Cube d L) : R :=
  if c.2 = S ∧ restrict S c.1 = x then 1 else 0

theorem probe_closed (S : Finset (Fin d)) (x : S → ZMod L) (c : Cube d L) :
    diff (probe R S x) c = 0 := by
  unfold diff
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : c.2.erase i = S
  · have hi : i ∉ S := h ▸ Finset.notMem_erase i c.2
    have hr (t : ZMod L) : restrict S (c.1 + Pi.single i t) = restrict S c.1 := by
      funext j
      have hn : j.val ≠ i := fun e => hi (e ▸ j.property)
      simp [restrict, hn]
    simp only [probe, face, hr, sub_self, mul_zero]
  · simp [probe, face, h]

variable [NeZero L]

def sheet (S : Directions d p) (y : Vertex d L) : Cell d L p → R :=
  fun c => ∑ x : S.val → ZMod L, if c = tile S y x then 1 else 0

theorem sheet_sum (S : Directions d p) (y : Vertex d L) (f : Cell d L p → R) :
    f ⬝ᵥ sheet R S y = ∑ x, f (tile S y x) := by
  unfold dotProduct sheet
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem sheet_cycle (S : Directions d (p+1)) (y : Vertex d L) :
    (torus R d L).boundary p (sheet R S y) = 0 := by
  funext a
  change (fun c : Cell d L (p+1) => entry R a.val c.val) ⬝ᵥ sheet R S y = 0
  rw [sheet_sum]
  unfold entry diff
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  change ∑ x, coeff R S.val i * _ = 0
  by_cases hi : i ∈ S.val
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    apply mul_eq_zero_of_right
    apply sub_eq_zero.mpr
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single (⟨i,hi⟩ : S.val) (1 : ZMod L)))
    intro x
    rw [face_tile S y x ⟨i,hi⟩]
    rfl
  · simp [coeff, hi]

theorem probe_sheet (S T : Directions d p) (x : S.val → ZMod L) (y : Vertex d L) :
    (fun c : Cell d L p => probe R S.val x c.val) ⬝ᵥ sheet R T y =
      if T = S then 1 else 0 := by
  rw [sheet_sum]
  by_cases h : T = S
  · subst T
    simp [probe, tile, restrict_embed]
  · have hn : T.val ≠ S.val := fun e => h (Subtype.ext e)
    simp [probe, tile, hn, h]

end
end PolymerGas.Cubical
