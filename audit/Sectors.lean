import PolymerGas

open PolymerGas PolymerGas.Gas ZMod
open scoped Classical

#print Gas.indicator
#print Gas.dualFintype
#print Gas.activityM
#print Gas.activityE
#print Gas.cross
#print Gas.Link
#print Gas.linkOfChoices
#print Gas.orderTerm
#print Gas.compatible
#print Gas.directed
#print Gas.zeta
#print Gas.tupleTerm
#print Gas.Good
#print Gas.setTerm
#print Gas.Contact.asCycle
#print Gas.separated
#print Gas.sector
#print Gas.magneticDual
#print Gas.electricDual
#print Gas.allowed
#print Gas.ordered
#print Gas.orderedSector
#print Gas.orderedFamilies

#check Gas.sector_factorial
#check Gas.families_ordered
#check Gas.fixed_ordered
#print Gas.sector_factorial
#print Gas.families_ordered
#print Gas.fixed_ordered
#print axioms Gas.sector_factorial
#print axioms Gas.families_ordered
#print axioms Gas.fixed_ordered

#check Gas.dual_sum_zero
#check Gas.dual_filter
#check Gas.resolve_pair
#check Gas.bilinear_difference
#check Gas.char_sum
#check Gas.sector_factor
#check Gas.link_exists
#check Gas.phase_indicator
#check Gas.enumeration_card
#check Gas.order_sum
#check Gas.order_zero
#check Gas.unordered_eq_ordered
#check Gas.pair_factor
#check Gas.compatible_iff
#check Gas.tuple_eq_orderTerm
#check Gas.set_sum
#check Gas.mixed_ordered
#check Gas.tuple_zero
#check Gas.tuple_cutoff
#check Gas.unordered_resolution
#check Gas.allowed_symm
#check Gas.allowed_irrefl
#check Gas.separated_eq_ordered
#check Gas.sector_ordered
#check Gas.fourier_resolved

#print Gas.dual_sum_zero
#print Gas.dual_filter
#print Gas.resolve_pair
#print Gas.bilinear_difference
#print Gas.char_sum
#print Gas.sector_factor
#print Gas.link_exists
#print Gas.phase_indicator
#print Gas.enumeration_card
#print Gas.order_sum
#print Gas.order_zero
#print Gas.unordered_eq_ordered
#print Gas.pair_factor
#print Gas.compatible_iff
#print Gas.tuple_eq_orderTerm
#print Gas.set_sum
#print Gas.mixed_ordered
#print Gas.tuple_zero
#print Gas.tuple_cutoff
#print Gas.unordered_resolution
#print Gas.allowed_symm
#print Gas.allowed_irrefl
#print Gas.separated_eq_ordered
#print Gas.sector_ordered
#print Gas.fourier_resolved

#print axioms Gas.dual_sum_zero
#print axioms Gas.dual_filter
#print axioms Gas.resolve_pair
#print axioms Gas.bilinear_difference
#print axioms Gas.char_sum
#print axioms Gas.sector_factor
#print axioms Gas.link_exists
#print axioms Gas.phase_indicator
#print axioms Gas.enumeration_card
#print axioms Gas.order_sum
#print axioms Gas.order_zero
#print axioms Gas.unordered_eq_ordered
#print axioms Gas.pair_factor
#print axioms Gas.compatible_iff
#print axioms Gas.tuple_eq_orderTerm
#print axioms Gas.set_sum
#print axioms Gas.mixed_ordered
#print axioms Gas.tuple_zero
#print axioms Gas.tuple_cutoff
#print axioms Gas.unordered_resolution
#print axioms Gas.allowed_symm
#print axioms Gas.allowed_irrefl
#print axioms Gas.separated_eq_ordered
#print axioms Gas.sector_ordered
#print axioms Gas.fourier_resolved

section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] Gas.dualFintype

example (x q : ZMod 3) :
    (Fintype.card (Module.Dual (ZMod 3) (ZMod 3)) : ℂ)⁻¹ *
    (∑ l : Module.Dual (ZMod 3) (ZMod 3), stdAddChar (l (x-q))) =
      if x=q then 1 else 0 := by
  rw [← Gas.dual_filter 3]
  by_cases h : x=q <;> simp [Gas.indicator,h]

private abbrev Triv := Empty → ZMod 3

example : (Fintype.card (Module.Dual (ZMod 3) Triv) : ℂ)⁻¹ *
      (∑ l : Module.Dual (ZMod 3) Triv, stdAddChar (l ((0 : Triv) - 0))) = 1 := by
  rw [← Gas.dual_filter 3]
  simp [Gas.indicator]

example : Gas.indicator (1 : ZMod 3) 2 = 0 ∧ Gas.indicator (1 : ZMod 3) (-2) = 1 := by
  simp [Gas.indicator, show (1 : ZMod 3) ≠ 2 by decide, show (-2 : ZMod 3) = 1 by decide]
end

example (A B : Type) [Fintype A] [Fintype B] (f : A → B → ℂ) (g : A → ℂ) :
    (∑ a, g a * ∑ b, f a b) = ∑ b, ∑ a, g a * f a b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

example : Fintype.card {v : Fin 0 → Bool // Function.Injective v ∧ Finset.univ.image v = ∅} = 1 := by
  rw [Gas.enumeration_card 0 ∅ (by simp)]
  rfl

example : Fintype.card {v : Fin 2 → Bool // Function.Injective v ∧ Finset.univ.image v = Finset.univ} = 2 := by
  rw [Gas.enumeration_card 2 _ (by simp)]
  rfl

section
variable (w v : Unit → ℂ) (p : Unit → Unit → ℂ)
private def disallow (_ _ : Unit) : Prop := False

example : 1 + Gas.zeta disallow disallow p (.inr ()) (.inl ()) = p () () ∧
    1 + Gas.zeta disallow disallow p (.inl ()) (.inr ()) = p () () := by
  simp [Gas.zeta]

example (u : Fin 0 → Unit ⊕ Unit) : Gas.tupleTerm disallow disallow w v p 0 u = 1 := by
  simp [Gas.tupleTerm]

example (u : Fin 2 → Unit ⊕ Unit) (h : ¬ Function.Injective u) :
    Gas.tupleTerm disallow disallow w v p 2 u = 0 :=
  Gas.tuple_zero disallow disallow w v p (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ h => h) u h
end
