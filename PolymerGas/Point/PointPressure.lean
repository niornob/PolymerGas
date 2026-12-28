import PolymerGas.Point.CorrectionSize
import PolymerGas.Point.ReferenceSize
import PolymerGas.Point.PointOrigin

/-! The full neutral trace has a bounded pressure at every positive Trotter number for large volumes. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def pointTraceLog := (referenceLog β J K N : ℂ) + reducedPointLog β J K g f M

def pointPressure := pointTraceLog β J K g f M / (L:ℂ)^D

def pointPressureCost (N D : ℕ) (β A B U s : ℝ) :=
  referenceCost N D β B U + (smallCostPerCell N D β A B s + 1)

theorem point_trace_exp {γ ε : ℝ} (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    (hc : Certified β J K g f M γ ε) :
    Complex.exp (pointTraceLog β J K g f M) =
    Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) := by
  have he : Complex.exp (reducedPointLog β J K g f M) = normalizedPoint β J K g f M :=
    hc.2.2.2.2.2.2.2.2.2.1
  rw [pointTraceLog,Complex.exp_add,reference_exp β J K N hb hj,he,normalizedPoint,
    mul_div_cancel₀ _ (point_factor_ne (torus (ZMod N) D L) β J K hb hj)]

theorem eventually_point_pressure {β A B U s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (_ : ∀ c, K c ≤ U)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M)
    let P := pointPressure β J K g f M
    let C := pointPressureCost N D β A B U s
    (pointPressure (N := N) β J K 0 0 M).im = 0 ∧
    Complex.exp ((L:ℂ)^D * P) = Z ∧ ‖P‖ ≤ C ∧ Real.exp (-(C * (L:ℝ)^D)) ≤ ‖Z‖ := by
  have hv := (uniform_decay N (show 0 < D from lt_of_lt_of_le (by decide : 0 < 3) h.dimension)
    h.ratio.1 h.ratio.2).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [point_certified hb ha hB hs₀ h,hv] with L hc hv
  intro _ M _ J K g f hj hjb hk hu hg hf hs
  have h₀ := hc M J K 0 0 hj hjb hk (by simp) (by simp) (by simpa using fun _ : Link D L => hs₀)
  have ht := hc M J K g f hj hjb hk hg hf hs
  have he := point_trace_exp β J K g f M hb hj ht
  have hm : ‖pointTraceLog β J K g f M‖ ≤ pointPressureCost N D β A B U s * (L:ℝ)^D := by
    rw [pointPressureCost,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (reference_size β J K N hb hj hjb (fun c => ha.trans (hk c)) hu)
      (reduced_point_size β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h hv.le ht))
  refine ⟨?_,?_,?_,?_⟩
  · apply Complex.conj_eq_iff_im.mp
    rw [pointPressure,pointTraceLog,map_div₀,map_pow,map_natCast,map_add,Complex.conj_ofReal,
      static_log_real β J K M h.dimension hb hj h₀]
  · have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [pointPressure,mul_div_cancel₀ _ (pow_ne_zero _ hn),he]
  · rw [pointPressure,norm_div,norm_pow,Complex.norm_natCast]
    have hp : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    exact (div_le_iff₀ (pow_pos hp _)).mpr hm
  · rw [← he,Complex.norm_exp,Real.exp_le_exp]
    exact (neg_le_neg hm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

end
end PolymerGas.Point
