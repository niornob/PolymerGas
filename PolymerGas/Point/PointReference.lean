import PolymerGas.Point.PointNonzero
import PolymerGas.Activity.RealTrace

/-! A real logarithm of the source-independent point-charge reference factor. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate Cluster ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] (β : ℝ)
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ)

def flatCount (N D L : ℕ) [NeZero L] :=
  Nat.card (LinearMap.ker ((torus (ZMod N) D L).d (0+1)))

def referenceLog (N : ℕ) :=
  Real.log (flatCount N D L) + β * (∑ c, K c) + ∑ a, Real.log (starBase N β (J a))

theorem flat_pos (N D L : ℕ) [NeZero N] [NeZero L] : 0 < flatCount N D L := Nat.card_pos

theorem reference_exp (N : ℕ) [NeZero N] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    Complex.exp (referenceLog β J K N) = pointFactor (torus (ZMod N) D L) β J K := by
  have hn : (0:ℝ) < flatCount N D L := by exact_mod_cast flat_pos N D L
  rw [← Complex.ofReal_exp,referenceLog,Real.exp_add,Real.exp_add,Real.exp_log hn,Real.exp_sum]
  simp only [Real.exp_log (base_pos hb (hj _)),Complex.ofReal_mul,Complex.ofReal_prod,
    Complex.ofReal_exp,Complex.ofReal_natCast,pointFactor,reference,flatCount,mul_assoc]
  rfl

theorem trace_real (N M : ℕ) [NeZero N] [NeZero M] :
    conj (Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) 0 0)^M)) =
    Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) 0 0)^M) := by
  rw [Activity.trace_partition,Gas.partition,map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [dotProduct_zero, AddChar.map_zero_eq_one, one_mul, map_mul, map_prod,
    Activity.static_W (torus (ZMod N) D L) 0 (β/M) K,
    Activity.static_V (torus (ZMod N) D L) 0 (β/M) J]

theorem normalized_real (N M : ℕ) [NeZero N] [NeZero M] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    conj (normalizedPoint (N := N) β J K 0 0 M) = normalizedPoint (N := N) β J K 0 0 M := by
  rw [normalizedPoint,← reference_exp β J K N hb hj,map_div₀,trace_real,← Complex.exp_conj,
    Complex.conj_ofReal]

end
end PolymerGas.Point
