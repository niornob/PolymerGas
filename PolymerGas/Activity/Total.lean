import PolymerGas.Activity.Interaction
import PolymerGas.Activity.Volume
import PolymerGas.Activity.Geometric

/-! Sum over every possible root to bound the prefactor in the cluster
tail. Retaining the size cutoff also gives the large-family estimate. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

def ratio (D : ℕ) (b : ℝ) := growth D * (b * Real.exp 1 ^ 2)
def volume (D L m : ℕ) : ℝ := 2^D * (L : ℝ)^D * m

variable {I : Type} {D L m : ℕ} [NeZero L] [NeZero m] {q : ℤ}
    (U : I → Finset (Site D L q m)) (z : I → ℂ) {b : ℝ}

theorem ratio_bound (D : ℕ) (hb : 0 < b) (ht : b ≤ threshold D) :
    0 < ratio D b ∧ ratio D b < 1 ∧ b * Real.exp 1 ^ 2 ≤ 1 - ratio D b := by
  have hh : 1 ≤ hitFactor D := by
    unfold hitFactor
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num))
  have hg : 0 < growth D := by unfold growth; positivity
  have hx := one_le_pow₀ (n := D+1) (show (1 : ℝ) ≤ 2 by norm_num)
  change b ≤ 1 / (2^(D+1) * Real.exp 1 ^ 2 * (hitFactor D + growth D)) at ht
  rw [le_div_iff₀ (by positivity)] at ht
  have he : b * Real.exp 1 ^ 2 * (1 + growth D) ≤ 1 := by
    refine le_trans ?_ ht
    rw [mul_assoc (2^(D+1) : ℝ),mul_left_comm (2^(D+1) : ℝ),← mul_assoc b (Real.exp 1 ^ 2)]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add hh le_rfl).trans (le_mul_of_one_le_left (by positivity) hx)) (by positivity)
  unfold ratio
  refine ⟨by positivity,?_,?_⟩ <;> nlinarith [show 0 < b * Real.exp 1 ^ 2 by positivity]

theorem total_layer (h : RootBound U z D b) (hb : 0 < b) (S : Finset I) (n : ℕ)
    (hs : ∀ i ∈ S, (U i).card = n+1) :
    (∑ i ∈ S, ‖z i‖ * Real.exp (2 * (U i).card)) ≤
      volume D L m * (b * Real.exp 1 ^ 2) * ratio D b ^ n := by
  have hroot (i) (hi : i ∈ S) : ∃ a ∈ U i, a ∈ Finset.univ := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (U i).card by rw [hs i hi]; omega)
    exact ⟨a,ha,Finset.mem_univ _⟩
  have ht := layer_sum U z D b h S Finset.univ (n+1) (by omega) hs hroot
  rw [Nat.add_sub_cancel,Finset.card_univ] at ht
  have hv : (Fintype.card (Site D L q m) : ℝ) ≤ volume D L m := by
    unfold volume
    exact_mod_cast site_volume D L m q
  have hg : 0 < growth D := by unfold growth; positivity
  calc
    _ = (∑ i ∈ S, ‖z i‖) * (Real.exp 1 ^ 2) ^ (n+1) := by
      rw [Finset.sum_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hs i hi]
      push_cast
      ring_nf
    _ ≤ volume D L m * (growth D ^ n * b ^ (n+1)) * (Real.exp 1 ^ 2) ^ (n+1) :=
      mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hv (by positivity)))
        (by positivity)
    _ = _ := by
      rw [ratio, mul_pow (growth D), mul_pow b, pow_succ b, pow_succ (Real.exp 1 ^ 2)]
      ring

theorem total_mass (h : RootBound U z D b) (hb : 0 < b) (ht : b ≤ threshold D)
    (S : Finset I) (r : ℕ) (hs : ∀ i ∈ S, r < (U i).card) :
    (∑ i ∈ S, ‖z i‖ * Real.exp (2 * (U i).card)) ≤ volume D L m * ratio D b ^ r := by
  obtain ⟨hp,hl,hc⟩ := ratio_bound D hb ht
  have hv : 0 ≤ volume D L m := by unfold volume; positivity
  refine (by_size U S (fun n => volume D L m * (b * Real.exp 1 ^ 2) * ratio D b ^ n)
    (fun i hi => Finset.card_pos.mp (Nat.zero_lt_of_lt (hs i hi)))
    (fun n T _ hn => total_layer U z h hb T n hn)).trans ?_
  rw [← Finset.mul_sum]
  have hg := geometric_cut hp.le hl r (S.image (fun i => sizeIndex (U i))) (by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have := hs i hi
    unfold sizeIndex
    omega)
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  rw [← mul_div_assoc, div_le_iff₀ (by linarith),mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end
end PolymerGas.Activity
