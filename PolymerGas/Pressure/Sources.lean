import PolymerGas.Quantum.Kernels
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The source norm is the maximum over sites of the joint sum over nonconstant modes of both species. -/

namespace PolymerGas.Pressure
open Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

abbrev Mode (N : ℕ) := {j : ZMod N // j ≠ 0}

abbrev SiteModes (N : ℕ) := PiLp 1 (fun _ : Mode N ⊕ Mode N => ℂ)

abbrev Sources (N : ℕ) (I : Type) := I → SiteModes N

def pack (g h : I → ZMod N → ℂ) : Sources N I :=
  fun i => WithLp.toLp 1 (Sum.elim (fun j => g i j.val) (fun j => h i j.val))

def readMode (side : Mode N → Mode N ⊕ Mode N) (s : Sources N I) (i : I) (j : ZMod N) :=
  if hj : j ≠ 0 then s i (side ⟨j,hj⟩) else 0

abbrev shiftSource (s : Sources N I) := readMode Sum.inl s
abbrev clockSource (s : Sources N I) := readMode Sum.inr s

omit [NeZero N] [Fintype I] in
theorem read_zero (side : Mode N → Mode N ⊕ Mode N) (s : Sources N I) (i : I) :
    readMode side s i 0 = 0 := dif_neg (not_not.mpr rfl)

omit [NeZero N] [Fintype I] in
theorem read_pack (g h : I → ZMod N → ℂ) (hg : ∀ i, g i 0 = 0) (hh : ∀ i, h i 0 = 0) :
    shiftSource (pack g h) = g ∧ clockSource (pack g h) = h := by
  constructor <;> funext i j <;> by_cases hj : j = 0 <;>
    simp [shiftSource,clockSource,readMode,pack,hj,hg,hh]

omit [NeZero N] [Fintype I] in
theorem pack_read (s : Sources N I) : pack (shiftSource s) (clockSource s) = s := by
  funext i
  apply WithLp.ofLp_injective 1
  funext j
  rcases j with j | j <;> simp [pack,shiftSource,clockSource,readMode,j.property]

omit [Fintype I] in
theorem site_norm (s : Sources N I) (i : I) :
    ‖s i‖ = ∑ j ∈ Finset.univ.erase (0 : ZMod N),
      (‖shiftSource s i j‖ + ‖clockSource s i j‖) := by
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ENNReal).toReal),
    Finset.sum_subtype _ (p := fun j : ZMod N => j ≠ 0) (F := inferInstance) (fun _ => by simp)]
  have he (side : Mode N → Mode N ⊕ Mode N) (j : Mode N) :
      readMode side s i j.val = s i (side j) := dif_pos j.property
  simp [Fintype.sum_sum_type,Finset.sum_add_distrib,shiftSource,clockSource,he]

theorem norm_le_iff (s : Sources N I) {r : ℝ} (hr : 0 ≤ r) :
    ‖s‖ ≤ r ↔ ∀ i, ∑ j ∈ Finset.univ.erase (0 : ZMod N),
      (‖shiftSource s i j‖ + ‖clockSource s i j‖) ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [site_norm]

theorem norm_lt_iff (s : Sources N I) {r : ℝ} (hr : 0 < r) :
    ‖s‖ < r ↔ ∀ i, ∑ j ∈ Finset.univ.erase (0 : ZMod N),
      (‖shiftSource s i j‖ + ‖clockSource s i j‖) < r := by
  rw [pi_norm_lt_iff hr]
  simp only [site_norm]

end
end PolymerGas.Pressure
