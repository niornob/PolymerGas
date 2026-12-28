import PolymerGas.Point.PointKP

/-! Labels of the small point-charge gas. The single-polymer factor includes its internal linking. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]

abbrev SmallLabel (N D L : ℕ) [NeZero L] :=
  {x : TorusField N D L // (∃ r, AtRoot r x) ∧ ¬ Large x}

def pointKernel (a x : SmallLabel N D L) := pairFactor a.val x.val - 1

def smallCost (γ : ℝ) (x : SmallLabel N D L) := fieldCost γ x.val

theorem label_filled (hd : 3 ≤ D) (hl : 16 ≤ L) (x : SmallLabel N D L) :
    Nonempty (Fillings x.val) :=
  small_fillings hd hl x.property.1.choose_spec.legal x.property.2

theorem kernel_symmetric (hd : 3 ≤ D) (hl : 16 ≤ L) (a x : SmallLabel N D L) :
    pointKernel a x = pointKernel x a := by
  obtain ⟨F,hF⟩ := pair_filled a.val (label_filled hd hl x)
  obtain ⟨A,hA⟩ := pair_filled x.val (label_filled hd hl a)
  have he : (spatialGraph D L).Apart a.val x.val ↔ (spatialGraph D L).Apart x.val a.val :=
    ⟨fun h i j hi hj hm => h j i hj hi ((spatialGraph D L).symm hm),
      fun h i j hi hj hm => h j i hj hi ((spatialGraph D L).symm hm)⟩
  simp only [pointKernel,hF,hA,interaction,he,cross_symm A F]

theorem kernel_norm (a x : SmallLabel N D L) : ‖1 + pointKernel a x‖ ≤ 1 := by
  rw [pointKernel,add_sub_cancel]
  exact pair_norm _ _

theorem kernel_diagonal (a : SmallLabel N D L) : pointKernel a a = -1 := by
  obtain ⟨r,hr⟩ := a.property.1
  have hn : ¬ (spatialGraph D L).Apart a.val a.val :=
    fun h => h r r hr.here hr.here ((spatialGraph D L).self _)
  simp only [pointKernel,pairFactor]
  split <;> simp [interaction,hn]

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def smallWeight (x : SmallLabel N D L) :=
  fieldWeight (torus (ZMod N) D L) β J K g f M x.val *
    globalPhase (torus (ZMod N) D L) x.val

theorem small_weight_norm (hd : 3 ≤ D) (hl : 16 ≤ L) (x : SmallLabel N D L) :
    ‖smallWeight β J K g f M x‖ = ‖fieldWeight (torus (ZMod N) D L) β J K g f M x.val‖ := by
  obtain ⟨F⟩ := label_filled hd hl x
  rw [smallWeight,internal_phase F x.property.1.choose_spec.legal,norm_mul,AddChar.norm_apply,mul_one]

end
end PolymerGas.Point
