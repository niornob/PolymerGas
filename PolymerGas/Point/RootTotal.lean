import PolymerGas.Point.RootSums
import PolymerGas.Activity.LargeMass

/-! Choose one occupied root per large component. A spatially uniform charge cannot pay for a large cycle. -/

namespace PolymerGas.Point
open Gas Cubical Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {r : TorusSite D L} {x y : TorusField N D L}

def Large (x : TorusField N D L) := L ≤ 8 * (linkCount x + tileCount x)

def rootChoice (x : TorusField N D L) : TorusSite D L :=
  if h : ∃ r, AtRoot r x then h.choose else .inl (origin D L)

theorem site_card (D L : ℕ) [NeZero L] :
    Fintype.card (TorusSite D L) = sitesPerCell D * L^D := by
  change Fintype.card (Cell D L (0:ℕ) ⊕ Cell D L (1:ℕ) ⊕ Cell D L (2:ℕ)) = _
  rw [Fintype.card_sum,Fintype.card_sum,card_cell,card_cell,card_cell,Nat.choose_zero_right,Nat.choose_one_right]
  unfold sitesPerCell
  ring

theorem large_total {w : TorusField N D L → ℝ} {a b c : ℝ} (h : ∀ r, RootSums r w a b c)
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, ∃ r, AtRoot r x) (hl : ∀ x ∈ S, Large x) :
    (∑ x ∈ S, w x) ≤ (sitesPerCell D : ℝ) * (L:ℝ)^D * (b+c) := by
  have maps : ∀ x ∈ S, rootChoice x ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine (Finset.sum_le_sum (g := fun _ => b+c) ?_).trans_eq ?_
  · intro r _
    apply nonuniform_roots (h r)
    · intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      rw [← he,rootChoice,dif_pos (hS x hx)]
      exact (hS x hx).choose_spec
    · intro x hx
      have hh := hl x (Finset.mem_filter.mp hx).1
      unfold Large at hh
      have := NeZero.pos L
      omega
  · rw [Finset.sum_const,Finset.card_univ,site_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]

def volumeTail (D L : ℕ) (b c : ℝ) :=
  (sitesPerCell D : ℝ) * (L:ℝ)^D * Real.exp (-(L:ℝ)/8) * (b+c)

theorem volume_tail_zero (D : ℕ) (b c : ℝ) :
    Tendsto (fun L => volumeTail D L b c) atTop (nhds 0) := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one D
    (Real.exp_pos (-(1:ℝ)/8)).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc := (hh.const_mul (sitesPerCell D : ℝ)).mul_const (b+c)
  rw [mul_zero,zero_mul] at hc
  refine hc.congr fun L => ?_
  rw [volumeTail,← Real.exp_nat_mul,show (L:ℝ)*(-1/8) = -(L:ℝ)/8 by ring]
  ring

end
end PolymerGas.Point
