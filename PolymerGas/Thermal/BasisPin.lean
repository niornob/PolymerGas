import PolymerGas.Thermal.SplitKet

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I] (U : Finset I)

omit [NeZero N] [Fintype I] in
theorem extend_label (j : I → ZMod N) (k : {i // i ∉ U} → ZMod N) :
    ∃ x : I → ZMod N, (∀ b ∈ U, x b = j b) ∧
      quditSplit N U x = ((quditSplit N U j).1,k) := by
  let e := quditSplit N U
  let x := e.symm ((e j).1,k)
  have he : e x = ((e j).1,k) := e.apply_symm_apply _
  exact ⟨x,fun b hb => congrArg (fun z => z.1 ⟨b,hb⟩) he,he⟩

theorem wave_pin {M : Op N I} (j : I → ZMod N)
    (hm : ∀ x, (∀ b ∈ U, x b = j b) → M *ᵥ wave x = wave x) :
    let Q := localPin (quditSplit N U) (unitScale N U • wave (quditSplit N U j).1)
    M * Q = Q := by
  let e := quditSplit N U
  let v := unitScale N U • wave (e j).1
  let T : (({i // i ∉ U} → ZMod N) → ℂ) →ₗ[ℂ] ((I → ZMod N) → ℂ) :=
    { toFun := productKet e v
      map_add' := by intro a b; funext x; simp [productKet,mul_add]
      map_smul' := by intro c a; funext x; simp [productKet,mul_left_comm] }
  apply localPin_sub
  intro b
  change M *ᵥ T (Pi.single b 1) = T (Pi.single b 1)
  rw [wave_resolution,map_sum,mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨x,hx,he⟩ := extend_label U j k
  have ht : T (wave k) = unitScale N U • wave x := by
    rw [← split_character U x,he]
    funext a
    change (unitScale N U * wave (e j).1 (e a).1) * wave k (e a).2 = _
    exact mul_assoc _ _ _
  rw [map_smul,ht,mulVec_smul,mulVec_smul,hm x hx]

theorem single_pin {M : Op N I} (j : I → ZMod N)
    (hm : ∀ x, (∀ b ∈ U, x b = j b) → M *ᵥ Pi.single x 1 = Pi.single x 1) :
    let Q := localPin (quditSplit N U) (Pi.single (quditSplit N U j).1 1)
    M * Q = Q := by
  apply localPin_sub
  intro b
  obtain ⟨x,hx,he⟩ := extend_label U j b
  have ht := split_single U x
  rw [he] at ht
  rw [ht,hm x hx]

end
end PolymerGas.Thermal
