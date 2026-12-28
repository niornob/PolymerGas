import PolymerGas.Cluster.Recurrence
import PolymerGas.Cluster.Relabel

/-! Label sums for a single component and its complement. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ)

def allWeight {n : ℕ} (u : Fin n → P) :=
  (∏ i, z (u i)) * factor ζ u Finset.univ

def connectedWeight {n : ℕ} (u : Fin n → P) :=
  (∏ i, z (u i)) * phi ζ u Finset.univ

def allSum (n : ℕ) := ∑ u : Fin n → P, allWeight ζ z u

def connectedSum (n : ℕ) := ∑ u : Fin n → P, connectedWeight ζ z u

theorem allSum_zero : allSum ζ z 0 = 1 := by
  simp [allSum, allWeight, factor, edges]

theorem connectedSum_zero : connectedSum ζ z 0 = 0 := by
  simp [connectedSum, connectedWeight, phi]

theorem allSum_cutoff (hd : ∀ a, ζ a a = -1) {n : ℕ} (hn : Fintype.card P < n) :
    allSum ζ z n = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  have h : ¬ Set.InjOn u (Finset.univ : Finset (Fin n)) := by
    intro hi
    have hc := Fintype.card_le_of_injective u (fun i j he =>
      hi (Finset.mem_univ i) (Finset.mem_univ j) he)
    exact hn.not_ge (by simpa using hc)
  rw [allWeight,repeat_zero ζ hd u _ h,mul_zero]

variable {n : ℕ} (a : Finset (Fin n))

def restrictLabels (u : Fin n → P) :=
  (u ∘ (a.orderEmbOfFin rfl), u ∘ ((Finset.univ \ a).orderEmbOfFin rfl))

theorem restrict_bijective : Function.Bijective (restrictLabels (P := P) a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v huv
    funext i
    by_cases h : i ∈ a
    · rw [← a.map_orderEmbOfFin_univ rfl] at h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact congrFun (congrArg Prod.fst huv) j
    · have h' : i ∈ Finset.univ \ a := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      rw [← (Finset.univ \ a).map_orderEmbOfFin_univ rfl] at h'
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h'
      exact congrFun (congrArg Prod.snd huv) j
  · have h : a.card ≤ n := by simpa using a.card_le_univ
    simp [Fintype.card_prod, Finset.card_sdiff_of_subset,
      ← pow_add, Nat.add_sub_of_le h]

omit [Fintype P] in
private theorem label_prod (u : Fin n → P) :
    (∏ i ∈ a, z (u i)) = ∏ j, z (u (a.orderEmbOfFin rfl j)) := by
  simpa only [Finset.map_orderEmbOfFin_univ] using
    Finset.prod_map Finset.univ (a.orderEmbOfFin rfl).toEmbedding (fun i => z (u i))

theorem sum_split :
    (∑ u : Fin n → P, (∏ i, z (u i)) * (phi ζ u a * factor ζ u (Finset.univ \ a))) =
      connectedSum ζ z a.card * allSum ζ z (Finset.univ \ a).card := by
  let f := fun p : (Fin a.card → P) × (Fin (Finset.univ \ a).card → P) =>
    connectedWeight ζ z p.1 * allWeight ζ z p.2
  calc
    _ = ∑ u : Fin n → P, f (restrictLabels a u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hc := phi_map (a.orderEmbOfFin rfl) ζ u Finset.univ
      have hf := factor_map ((Finset.univ \ a).orderEmbOfFin rfl) ζ u Finset.univ
      rw [Finset.map_orderEmbOfFin_univ] at hc hf
      rw [← Finset.prod_sdiff (Finset.subset_univ a), label_prod z (Finset.univ \ a), label_prod z a, hc, hf]
      dsimp [f, restrictLabels, connectedWeight, allWeight, Function.comp_def]
      ring
    _ = ∑ p, f p := (Equiv.ofBijective _ (restrict_bijective a)).sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type, connectedSum, allSum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl

end
end PolymerGas.Cluster
