import PolymerGas.Cluster.Labels

/-! Distribute the positions other than the marked one and recover the factorials. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ)

theorem sum_by_root {n : ℕ} (x : Fin n) :
    allSum ζ z n = ∑ a ∈ Finset.univ.powerset with x ∈ a,
      connectedSum ζ z a.card * allSum ζ z (Finset.univ \ a).card := by
  unfold allSum
  conv_lhs =>
    arg 2
    ext u
    rw [allWeight, root_recurrence ζ u (Finset.mem_univ x), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_split ζ z a

private theorem marked_subsets {V : Type} [DecidableEq V] {s : Finset V} {x : V}
    (hx : x ∈ s) (f : Finset V → ℂ) :
    (∑ a ∈ s.powerset with x ∈ a, f a) = ∑ a ∈ (s.erase x).powerset, f (insert x a) := by
  rw [Finset.sum_filter]
  conv_lhs => arg 1; rw [← Finset.insert_erase hx]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase x s)]
  have h : ∀ a ∈ (s.erase x).powerset, x ∉ a :=
    fun _ ha he => Finset.notMem_erase _ _ (Finset.mem_powerset.mp ha he)
  rw [Finset.sum_eq_zero (fun a ha => if_neg (h a ha)), zero_add]
  simp

theorem labelled_recurrence (n : ℕ) :
    allSum ζ z (n+1) = ∑ j ∈ Finset.range (n+1),
      (n.choose j : ℂ) * (connectedSum ζ z (j+1) * allSum ζ z (n-j)) := by
  let x : Fin (n+1) := 0
  let s := (Finset.univ : Finset (Fin (n+1))).erase x
  have hc : s.card = n := by simp [s]
  rw [sum_by_root ζ z x, marked_subsets (Finset.mem_univ x), Finset.sum_powerset, hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcard : (s.powersetCard j).card = n.choose j := by rw [Finset.card_powersetCard, hc]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨has,haj⟩ := Finset.mem_powersetCard.mp ha
  have hx : x ∉ a := fun h => Finset.notMem_erase _ _ (has h)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hx,
    haj, Finset.card_univ, Fintype.card_fin, Nat.add_sub_add_right]

def partitionCoeff (n : ℕ) := (n.factorial : ℂ)⁻¹ * allSum ζ z n

def logCoeff (n : ℕ) := (n.factorial : ℂ)⁻¹ * connectedSum ζ z n

theorem coeff_recurrence (n : ℕ) :
    partitionCoeff ζ z (n+1) * (n + 1 : ℂ) =
      ∑ j ∈ Finset.range (n+1), logCoeff ζ z (j+1) * (j + 1 : ℂ) * partitionCoeff ζ z (n-j) := by
  rw [partitionCoeff, labelled_recurrence, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (n.choose j : ℂ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [logCoeff, partitionCoeff, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hd : ((n-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  field_simp
  linear_combination (connectedSum ζ z (j+1) * allSum ζ z (n-j)) * he

end
end PolymerGas.Cluster
