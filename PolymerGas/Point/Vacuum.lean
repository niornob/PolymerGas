import PolymerGas.Point.SwapPhase

/-! After summing every unconstrained zero star once, the empty marked field has weight one. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

theorem quiet_star (M : ℕ) [NeZero M] (j : ℝ) (hb : 0 ≤ β) (hj : 0 ≤ j) :
    (∑ n : ZMod M → ZMod N, if ∑ i, n i = 0 then vertexWeight β j n else 0) = 1 := by
  calc
    _ = starMass (fun _ : ZMod M => (↑(β/M : ℝ) : ℂ)) j (0 : ZMod N) / (starBase N β j : ℂ) := by
      rw [starMass,Finset.sum_div]
      exact Finset.sum_congr (by ext; simp) fun n _ => by simp [vertexWeight,ite_div]
    _ = 1 := by
      rw [star_mesh,← star_complex]
      have h : starWeight β j (0 : ZMod N) = starBase N β j := by simp [starWeight,starBase]
      rw [h,div_self (Complex.ofReal_ne_zero.mpr (base_pos hb hj).ne')]

def quiet (n : X.cell 0 → ZMod M → ZMod N) : ZMod M → Layer X :=
  fun i => (fun a => n a i,fun _ => none,fun _ => none)

theorem quiet_weight (n : X.cell 0 → ZMod M → ZMod N) :
    spatialWeight X β J K g f (quiet X n) (flux X 0) = ∏ a, vertexWeight β (J a) (n a) := by
  have he (b) : edgeAt X (quiet X n) b = emptyHistory (Slots M) N := by
    funext j
    cases j <;> rfl
  have hd (c) := no_drift X (quiet X n) c (fun b _ => he b)
  have hp (b) := phase_empty X (quiet X n) b (he b)
  have hz (c) : faceWeight (M := M) β (K c) (flux X 0 c) 0 = 1 := by
    apply Finset.prod_eq_one
    intro i _
    change Gas.magnetic _ ((0:ZMod N) - 0) = 1
    rw [sub_zero]
    exact Gas.magnetic_zero _ (Activity.vertical_zero _ _).1
  simp only [spatialWeight,hd,hz,he,ordering_all,hp,Finset.prod_const_one,one_mul,mul_one]
  simp [edgeWeight,history,emptyHistory,amplitude,quiet]

theorem vacuum (M : ℕ) [NeZero M] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    fieldWeight X β J K g f M 0 = 1 := by
  rw [field_sum]
  let w := fun a (n : ZMod M → ZMod N) =>
    if ∑ i, n i = 0 then vertexWeight β (J a) n else 0
  calc
    _ = ∑ n : X.cell 0 → ZMod M → ZMod N, ∏ a, w a (n a) := by
      symm
      have hin : Function.Injective (quiet (M := M) X) := by
        intro n m he
        exact congrArg (starAt X) he
      refine Fintype.sum_of_injective _ hin _ _ ?_ ?_
      · intro u hu
        rw [if_neg]
        intro h
        apply hu
        refine ⟨starAt X u, (histories X M).injective (Prod.ext rfl (funext fun b => ?_))⟩
        have h₀ := empty_of_zero X 0 u h (b := b) rfl
        change edgeAt X (quiet X (starAt X u)) b = edgeAt X u b
        rw [h₀]
        funext j
        cases j <;> rfl
      · intro n
        have he (b) : edgeAt X (quiet X n) b = emptyHistory (Slots M) N := by
          funext j
          cases j <;> rfl
        rw [quiet_weight]
        by_cases h : ∀ a, ∑ i, n a i = 0
        · rw [if_pos (show Fits X 0 (quiet X n) from ⟨h,fun b => (suits_zero _).mpr (he b)⟩)]
          exact Finset.prod_congr rfl fun a _ => if_pos (h a)
        · rw [if_neg (fun hf => h hf.1)]
          obtain ⟨a,ha⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
    _ = 1 := by
      rw [← Fintype.prod_sum w]
      exact Finset.prod_eq_one fun a _ => quiet_star β M (J a) hb (hj a)

end
end PolymerGas.Point
