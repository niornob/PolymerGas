import PolymerGas.Geometry.Kunneth
import PolymerGas.Cubical.Winding

/-! Separate counts of horizontal cells and vertical slabs on the fine
grid. Spatial and thermal winding give additive support bounds. -/
namespace PolymerGas.Cubical
noncomputable section

variable {N d L M : ℕ} [NeZero N] [NeZero L] [NeZero M] {p : ℤ}

def mass {A : Type} [Fintype A] (z : A → ZMod N) : ℕ :=
  ∑ a, if z a ≠ 0 then 1 else 0

omit [NeZero N] in
theorem mass_card {A : Type} [Fintype A] (z : A → ZMod N) :
    mass z = (Finset.univ.filter fun a => z a ≠ 0).card := by
  rw [mass, ← Finset.sum_filter]
  simp

variable (X : Cellular (ZMod N))

omit [NeZero N] in
theorem mass_split (z : Spacetime.Col X p M) :
    mass z = (∑ i, mass (hor X p z i)) + ∑ i, mass (vert X p z i) := by
  unfold mass
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

omit [NeZero N] in
theorem mass_collapse (z : Spacetime.Col X p M) :
    mass (Spacetime.collapse X p z) ≤ ∑ i, mass (hor X p z i) := by
  unfold mass
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : ZMod M) (b : X.cell (p+1)) => if hor X p z i b ≠ 0 then (1 : ℕ) else 0)]
  apply Finset.sum_le_sum
  intro b _
  split
  · next hn =>
    have he : ∃ i, hor X p z i b ≠ 0 := by
      by_contra! h
      exact hn (by rw [Spacetime.collapse,Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => h i)
    obtain ⟨i,hi⟩ := he
    exact (show 1 ≤ (if hor X p z i b ≠ 0 then (1 : ℕ) else 0) by rw [if_pos hi]).trans
      (Finset.single_le_sum (f := fun j => if hor X p z j b ≠ 0 then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · exact Nat.zero_le _

open Spacetime

abbrev torusTime (N d L M : ℕ) [NeZero L] [NeZero M] (p : ℤ) :=
  (product (torus (ZMod N) d L) M).presentation p

theorem spatial_mass (z : (torusTime N d L M p).Cycle)
    (h : spatialClass (torus (ZMod N) d L) p M ((torusTime N d L M p).proj z) ≠ 0) :
    L ^ (p+1+1).toNat ≤ ∑ i, mass (hor (torus (ZMod N) d L) (p+1) z.val i) := by
  rw [spatial_proj] at h
  refine le_trans ?_ (mass_collapse _ z.val)
  rw [mass_card]
  exact winding_support _ h

theorem thermal_mass (z : (torusTime N d L M p).Cycle) (i : ZMod M)
    (h : cutClass (torus (ZMod N) d L) p i ((torusTime N d L M p).proj z) ≠ 0) :
    M * L ^ (p+1).toNat ≤ ∑ j, mass (vert (torus (ZMod N) d L) (p+1) z.val j) := by
  have he (j : ZMod M) : L ^ (p+1).toNat ≤ mass (vert (torus (ZMod N) d L) (p+1) z.val j) := by
    rw [cut_independent _ _ i j,cut_proj] at h
    rw [mass_card]
    exact winding_support _ h
  simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j))

theorem winding_mass (z : (torusTime N d L M p).Cycle)
    (hz : (torusTime N d L M p).proj z ≠ 0) :
    min (L ^ (p+1+1).toNat) (M * L ^ (p+1).toNat) ≤ mass z.val := by
  let X := torus (ZMod N) d L
  rw [mass_split X (p := p+1)]
  by_cases hh : spatialClass X p M ((torusTime N d L M p).proj z) = 0
  · have hv : cutClass X p (0 : ZMod M) ((torusTime N d L M p).proj z) ≠ 0 := by
      intro he
      exact hz (winding_zero X p 0 _ (Prod.ext hh he))
    exact (min_le_right _ _).trans ((thermal_mass z 0 hv).trans (Nat.le_add_left _ _))
  · exact (min_le_left _ _).trans ((spatial_mass z hh).trans (Nat.le_add_right _ _))

theorem mixed_mass (z : (torusTime N d L M p).Cycle) (i : ZMod M)
    (hs : spatialClass (torus (ZMod N) d L) p M ((torusTime N d L M p).proj z) ≠ 0)
    (ht : cutClass (torus (ZMod N) d L) p i ((torusTime N d L M p).proj z) ≠ 0) :
    L ^ (p+1+1).toNat + M * L ^ (p+1).toNat ≤ mass z.val := by
  rw [mass_split (torus (ZMod N) d L) (p := p+1)]
  exact Nat.add_le_add (spatial_mass z hs) (thermal_mass z i ht)

end
end PolymerGas.Cubical
