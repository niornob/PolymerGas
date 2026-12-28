import PolymerGas.Gas.Phases

namespace PolymerGas.Activity
open ZMod AddChar
open scoped Classical
noncomputable section

theorem split_character {N : ℕ} [NeZero N] {X Y I J : Type}
    [AddCommGroup X] [Module (ZMod N) X] [AddCommGroup Y] [Module (ZMod N) Y]
    (F : Y →ₗ[ZMod N] X →ₗ[ZMod N] ZMod N) (a : X) (b : Y)
    (x : I → X) (y : J → Y) (S : Finset I) (T : Finset J) :
    ZMod.stdAddChar (-(F (b + ∑ j ∈ T, y j) (a + ∑ i ∈ S, x i))) =
      ZMod.stdAddChar (-(F b a)) *
        (∏ i ∈ S, ZMod.stdAddChar (-(F b (x i)))) *
        (∏ j ∈ T, ZMod.stdAddChar (-(F (y j) a))) *
        ∏ i ∈ S, ∏ j ∈ T, ZMod.stdAddChar (-(F (y j) (x i))) := by
  have harg :
      -(F (b + ∑ j ∈ T, y j) (a + ∑ i ∈ S, x i)) =
        -(F b a) + (∑ i ∈ S, -(F b (x i))) +
          (∑ j ∈ T, -(F (y j) a)) +
          ∑ i ∈ S, ∑ j ∈ T, -(F (y j) (x i)) := by
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    simp only [Finset.sum_add_distrib]
    simp only [neg_add, Finset.sum_neg_distrib]
    abel
  rw [harg, map_add_eq_mul, map_add_eq_mul, map_add_eq_mul]
  rw [Gas.char_sum S (fun i => -(F b (x i)))]
  rw [Gas.char_sum T (fun j => -(F (y j) a))]
  rw [Gas.char_sum S (fun i => ∑ j ∈ T, -(F (y j) (x i)))]
  simp_rw [Gas.char_sum T (fun j => -(F (y j) (x _)))]

end
end PolymerGas.Activity
