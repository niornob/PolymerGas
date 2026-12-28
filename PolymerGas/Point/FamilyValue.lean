import PolymerGas.Point.Roster
import PolymerGas.Point.PhaseAddition

/-! The exact weight of a fixed family vanishes on contact. Its insertion identity holds even if the original family has zero weight. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

def familyValue (z : TorusField N D L → ℂ) (s : Finset (TorusField N D L)) : ℂ :=
  if Separated s then (∏ a ∈ s, z a) * phase (∑ a ∈ s, a) else 0

theorem family_empty (z : TorusField N D L → ℂ) : familyValue z ∅ = 1 := by
  have he : Separated (∅ : Finset (TorusField N D L)) := by simp [Separated]
  rw [familyValue,if_pos he,Finset.prod_empty,Finset.sum_empty,total_phase_empty,mul_one]

theorem family_majorant (z : TorusField N D L → ℂ) {s : Finset (TorusField N D L)}
    (hs : s ⊆ roster N D L) : ‖familyValue z s‖ ≤ ∏ a ∈ s, ‖z a‖ := by
  rw [← norm_prod]
  unfold familyValue
  split
  · next hd =>
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (global_norm _ (roster_legal hs hd))
  · rw [norm_zero]
    exact norm_nonneg _

theorem pair_separated (a : TorusField N D L) (hf : Nonempty (Fillings x))
    (h : (spatialGraph D L).Apart a x) :
    pairFactor a x = stdAddChar (crossTerm a (Classical.choice hf)) := by
  rw [pairFactor,dif_pos hf,interaction,if_pos h]

theorem pair_excluded (a : TorusField N D L) (h : ¬ (spatialGraph D L).Apart a x) :
    pairFactor a x = 0 := by
  unfold pairFactor
  split
  · rw [interaction,if_neg h]
  · rfl

theorem family_insert (z : TorusField N D L → ℂ) {s : Finset (TorusField N D L)}
    (hs : s ⊆ roster N D L) (hx : x ∉ s) (hr : x ∈ roster N D L)
    (hf : Nonempty (Fillings x)) :
    familyValue z (insert x s) =
      familyValue z s * (z x * phase x) * ∏ a ∈ s, pairFactor a x := by
  by_cases hd : Separated s
  · by_cases hh : ∀ a ∈ s, (spatialGraph D L).Apart a x
    · have hi := (separated_insert hx).mpr ⟨hd,hh⟩
      have hu := roster_legal (Finset.insert_subset hr hs) hi
      rw [Finset.sum_insert hx,add_comm] at hu
      have he := phase_add_filled (Classical.choice hf) (roster_legal hs hd)
        (mem_roster.mp hr).choose_spec.legal hu
      rw [cross_product] at he
      rw [familyValue,if_pos hi,Finset.prod_insert hx,Finset.sum_insert hx,
        add_comm x,he,familyValue,if_pos hd,Finset.prod_congr (s₁ := s) rfl
          (fun a ha => pair_separated a hf (hh a ha))]
      ring
    · have hi : ¬ Separated (insert x s) := fun h => hh ((separated_insert hx).mp h).2
      push Not at hh
      obtain ⟨a,ha,hn⟩ := hh
      have hp : (∏ b ∈ s, pairFactor b x) = 0 := Finset.prod_eq_zero ha (pair_excluded a hn)
      rw [familyValue,if_neg hi,hp,mul_zero]
  · have hi : ¬ Separated (insert x s) := fun h => hd ((separated_insert hx).mp h).1
    rw [familyValue,if_neg hi,familyValue,if_neg hd,zero_mul,zero_mul]

end
end PolymerGas.Point
