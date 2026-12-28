import PolymerGas.Thermal.MarkedGrid

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (τ : ℝ) (n : ℕ)

def zTime (τ : ℝ) (n : ℕ) (i : ZMod (n+2)) :=
  if i = 0 then τ/2 else if i = 1 then τ/2 else τ

def xTime (τ : ℝ) (n : ℕ) (i : ZMod (n+2)) :=
  if i = 0 then 0 else τ

theorem unmarked_steps (i : ZMod (n+2)) :
    unmarked X p J K g f τ n i =
      ordinary X p J K g f (xTime τ n i) (zTime τ n i) := by
  unfold unmarked measured refineCircle zTime xTime
  split
  · have hs (a : X.cell p) : eventCoeff (N := N) (fun _ => 1) = Vperp 0 (J a) := by
      funext j
      simp [event_one,Vperp]
    have hl (b : X.cell (p+1)) : Wperp p 0 (0 : ZMod N → ℂ) = Wperp p 0 (g b) := by
      funext j
      simp [Wperp]
    simp only [insertion,ordinary,Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_ofNat,
      mul_one,← hs,← hl]
  split <;> simp

theorem duration_totals :
    (∑ i, zTime τ n i) = (n+1:ℝ)*τ ∧ (∑ i, xTime τ n i) = (n+1:ℝ)*τ := by
  have hz (i : ZMod (n+2)) :
      zTime τ n i = τ - (if i = 0 then τ/2 else 0) - (if i = 1 then τ/2 else 0) := by
    haveI : Fact (1 < n+2) := ⟨by omega⟩
    by_cases h : i = 0
    · simp [h,zTime]
      ring
    simp [zTime,h]
    split <;> ring
  have hx (i : ZMod (n+2)) : xTime τ n i = τ - (if i = 0 then τ else 0) := by
    unfold xTime
    split <;> simp
  simp_rw [hz,hx,Finset.sum_sub_distrib]
  simp [ZMod.card]
  constructor <;> ring

end
end PolymerGas.Thermal
