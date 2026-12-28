import PolymerGas.Duality.PairedObservables

/-! Identify the products of spectral projectors on complete bases. -/
namespace PolymerGas.Duality
open Quantum Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

theorem joint_eigen (U : A → Matrix I I ℂ) (v : I → ℂ) (x j : A → ZMod N)
    (hv : ∀ i, U i *ᵥ v = stdAddChar (x i) • v) :
    joint U j *ᵥ v = if x = j then v else 0 := by
  have he (l : List A) :
      (l.map fun i => spectral (U i) (j i)).prod *ᵥ v =
        if ∀ i ∈ l, x i = j i then v else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih]
      simp only [List.forall_mem_cons]
      by_cases h : ∀ i ∈ l, x i = j i
      · rw [if_pos h, spectral_eigen _ _ _ _ (hv a)]
        by_cases ha : x a = j a
        · rw [if_pos ha, one_smul, if_pos (And.intro ha h)]
        · rw [if_neg ha, zero_smul]
          exact (if_neg (fun e => ha e.1)).symm
      · rw [if_neg h, mulVec_zero]
        exact (if_neg (fun e => h e.2)).symm
  rw [joint, he]
  simp [funext_iff]

variable (X : Cellular (ZMod N)) (p : ℕ)

theorem electric_wave (a : X.Col p) (j : X.Col (p+1)) :
    electricOutcome X p a *ᵥ wave j = if starLabel X p j = a then wave j else 0 :=
  joint_eigen (Quantum.star X p) _ _ _ (fun i => star_wave X p i j)

theorem magnetic_basis (b : X.Col (p+1+1)) (u : X.Col (p+1)) :
    magneticOutcome X p b *ᵥ Pi.single u 1 =
      if X.d (p+1) u = b then (Pi.single u 1 : State X p) else 0 :=
  joint_eigen (plaquette X p) _ _ _ (fun c => plaquette_basis p c u)

theorem magnetic_diagonal (b : X.Col (p+1+1)) :
    magneticOutcome X p b = diagonal fun u => if X.d (p+1) u = b then 1 else 0 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [magnetic_basis, diagonal_mulVec_single]
  split <;> simp

theorem magnetic_complete : ∑ b, magneticOutcome X p b = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [sum_mulVec, one_mulVec]
  simp only [magnetic_basis, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem magnetic_product (b c : X.Col (p+1+1)) :
    magneticOutcome X p b * magneticOutcome X p c =
      if b = c then magneticOutcome X p b else 0 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [← Matrix.mulVec_mulVec, magnetic_basis]
  by_cases hc : X.d (p+1) u = c
  · rw [if_pos hc, magnetic_basis, hc]
    by_cases h : b = c
    · subst b
      rw [if_pos rfl, if_pos rfl, magnetic_basis, if_pos hc]
    · rw [if_neg (Ne.symm h), if_neg h, zero_mulVec]
  · rw [if_neg hc, mulVec_zero]
    split
    · next h => subst b; rw [magnetic_basis, if_neg hc]
    · rw [zero_mulVec]

theorem magnetic_adjoint (b : X.Col (p+1+1)) :
    (magneticOutcome X p b)ᴴ = magneticOutcome X p b := by
  rw [magnetic_diagonal, diagonal_conjTranspose]
  congr 1
  funext u
  simp

end
end PolymerGas.Duality
