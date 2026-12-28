import PolymerGas.Cluster.Counts

namespace PolymerGas.Cluster
open scoped Classical

private theorem marked_subsets_real {V : Type} [DecidableEq V] {s : Finset V} {x : V}
    (hx : x ∈ s) (f : Finset V → ℝ) :
    (∑ a ∈ s.powerset with x ∈ a, f a) =
      ∑ a ∈ (s.erase x).powerset, f (insert x a) := by
  rw [Finset.sum_filter]
  conv_lhs => arg 1; rw [← Finset.insert_erase hx]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase x s)]
  have h : ∀ a ∈ (s.erase x).powerset, x ∉ a :=
    fun _ ha he => Finset.notMem_erase _ _ (Finset.mem_powerset.mp ha he)
  rw [Finset.sum_eq_zero (fun a ha => if_neg (h a ha)), zero_add]
  simp

theorem marked_count {V : Type} [DecidableEq V] (s : Finset V) (x : V)
    (hx : x ∈ s) (f : ℕ → ℝ) :
    (∑ a ∈ s.powerset with x ∈ a, f a.card) =
      ∑ j ∈ Finset.range s.card, ((s.card - 1).choose j : ℝ) * f (j+1) := by
  have hs : 1 ≤ s.card := Finset.one_le_card.mpr ⟨x, hx⟩
  rw [marked_subsets_real hx (fun a => f a.card), Finset.sum_powerset,
    Finset.card_erase_of_mem hx, Nat.sub_add_cancel hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hcard : ((s.erase x).powersetCard j).card = (s.card - 1).choose j := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haj : a.card = j := (Finset.mem_powersetCard.mp ha).2
  have hxna : x ∉ a := fun h => Finset.notMem_erase _ _
    ((Finset.mem_powersetCard.mp ha).1 h)
  rw [Finset.card_insert_of_notMem]
  · rw [haj]
  · exact hxna

example {V : Type} [DecidableEq V] (x : V) (f : ℕ → ℝ) :
    (∑ a ∈ ({x} : Finset V).powerset with x ∈ a, f a.card) = f 1 := by
  simpa using marked_count ({x} : Finset V) x (by simp) f

end PolymerGas.Cluster
