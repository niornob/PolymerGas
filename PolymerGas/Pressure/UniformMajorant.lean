import PolymerGas.Pressure.Family

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Quantum
open scoped Classical
noncomputable section

variable {N D p m : ℕ} [NeZero N] [NeZero m]

def logMajorant (δ B : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => B * Real.exp (-δ)^n) (fun n => (1/2)^n)

theorem majorant_summable {δ : ℝ} (hd : 0 < δ) (B : ℝ) : Summable (logMajorant δ B) := by
  have ha := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left B
  exact Summable.sum _ ha (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem AbsoluteLog.normalized {E : Type} {S : LogSeries E} {U : Set E} {P : E → ℂ}
    {L d : ℕ} [NeZero L] {B δ : ℝ}
    (h : AbsoluteLog S U ((L:ℂ)^d) P δ (B*(L:ℝ)^d)) (x : E) (hx : x ∈ U) (i : ℕ ⊕ ℕ) :
    ‖S.term x i / (L:ℂ)^d‖ ≤ logMajorant δ B i := by
  have hv : 1 ≤ (L:ℝ)^d := one_le_pow₀ (by exact_mod_cast NeZero.pos L)
  rw [norm_div,norm_pow,Complex.norm_natCast]
  rcases i with n | n
  · rw [div_le_iff₀ (zero_lt_one.trans_le hv)]
    exact ((S.dominates x n).trans (h.rate x hx n)).trans_eq (mul_right_comm _ _ _)
  · exact (div_le_self (norm_nonneg _) hv).trans (log_term_geometric (h.small x hx) n)

/-- One summable bound for the pressure series after dividing by volume.
The bound is independent of the side, mesh, coupling arrays and source. -/
theorem Thermodynamic.majorant {H : PressureFamily N D p m} {β s : ℝ}
    (h : Thermodynamic H β s) :
    ∃ R : ℝ, s < R ∧ ∃ b : ℕ ⊕ ℕ → ℝ, Summable b ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] J K, H.allowed L J K →
        ∀ (M : ℕ) [NeZero M] (hM : m ≤ M) (x : CellSources N D p L), ‖x‖ ≤ R →
          ∀ i, ‖(H.series L J K M hM).term x i / (L:ℂ)^D‖ ≤ b i := by
  obtain ⟨R,_,δ,B,hr,hd,hv,_⟩ := h
  refine ⟨R,hr,logMajorant δ B,majorant_summable hd B,?_⟩
  filter_upwards [hv] with L hl
  intro _ J K hJK M _ hM x hx i
  exact ((hl J K hJK).2 M hM).normalized x (by simpa using hx) i

end
end PolymerGas.Pressure
