import PolymerGas.Pressure.MeshGap

/-! The complex pressure restricts to the usual real logarithm on any
connected Hermitian family through the origin. -/

namespace PolymerGas.Pressure
open Filter Topology
noncomputable section

variable {E : Type} [TopologicalSpace E] {U : Set E} {o : E} {v C : ℝ} {F P : E → ℂ}

theorem MeshBound.real_log (h : MeshBound U o v C F P) {S : Set E} (hs : S ⊆ U)
    (hu : IsPreconnected S) (ho : o ∈ S) (hv : 0 < v)
    (hz : ∀ s ∈ S, 0 < (F s).re ∧ (F s).im = 0) :
    ∀ s ∈ S, P s = ↑(Real.log (F s).re / v) := by
  let Q : E → ℂ := fun s => ↑(Real.log (F s).re)
  let D := fun s => (v:ℂ) * P s - Q s
  have hc := (continuousOn_const (c := (v:ℂ))).mul (h.1.mono hs)
  have hf : ContinuousOn F S := hc.cexp.congr fun s ht => (h.2.2 s (hs ht)).1.symm
  have hq : ContinuousOn Q S :=
    Complex.continuous_ofReal.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn hf).log fun s ht => (hz s ht).1.ne')
  have hd (s : E) (ht : s ∈ S) : Complex.exp (D s) = 1 := by
    have he : Complex.exp (Q s) = F s := by
      rw [show Q s = ↑(Real.log (F s).re) from rfl,← Complex.ofReal_exp,
        Real.exp_log (hz s ht).1]
      exact Complex.ext rfl (hz s ht).2.symm
    rw [show D s = (v:ℂ) * P s - Q s from rfl,Complex.exp_sub,(h.2.2 s (hs ht)).1,← he,
      div_self (Complex.exp_ne_zero _)]
  have he := branch_near_one (D := D) hu ho (hc.sub hq)
    (by simp [D,Q,h.2.1]) (fun s ht => by simp [hd s ht])
  intro s ht
  have hn : D s = 0 := by simpa [hd s ht] using he s ht
  have heq : (v:ℂ) * P s = Q s := sub_eq_zero.mp hn
  rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast hv.ne' : (v:ℂ) ≠ 0),mul_comm]
  exact heq

end
end PolymerGas.Pressure
