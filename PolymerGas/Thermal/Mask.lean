import PolymerGas.Thermal.ReadCut

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (t : ℂ) (A : X.cell p → ZMod N → ℂ) (B : X.cell (p+1+1) → ZMod N → ℂ)
    (n : ℕ) (m : Col X (p+1) (n+2)) (e : Col X p (n+2))

theorem mask_magnetic :
    (∏ c, gridW (measured X p J K g f t A B n) c (m c)) =
      (∏ c, B c ((readCut m (0 : Col X p (n+2))).2 c)) *
        ∏ c, gridW (unmarked X p J K g f t n) c (m c) := by
  let w (c : Cell X (p+1) (n+2)) : ℂ := Sum.elim
    (fun z => if z.1 = 0 then B z.2 (m (.inl z)) else 1) (fun _ => 1) c
  have hw : (∏ c, w c) = ∏ c, B c ((readCut m (0 : Col X p (n+2))).2 c) := by
    rw [Fintype.prod_sum_type]
    simp [Fintype.prod_prod_type,w,readCut]
  rw [← hw,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro (⟨i,c⟩|⟨i,b⟩) _ <;> by_cases hi : i = 0 <;>
    simp [gridW,w,unmarked,measured,refineCircle,insertion,hi,mul_comm]

theorem mask_electric :
    (∏ c, Gas.coeff (gridV (measured X p J K g f t A B n) c) (e c)) =
      (∏ a, A a ((readCut (0 : Col X (p+1) (n+2)) e).1 a)) *
        ∏ c, Gas.coeff (gridV (unmarked X p J K g f t n) c) (e c) := by
  let v (c : Cell X p (n+2)) : ℂ := Sum.elim (fun _ => 1)
    (fun z => if z.1 = 0 then A z.2 (e (.inr z)) else 1) c
  have hv : (∏ c, v c) = ∏ a, A a ((readCut (0 : Col X (p+1) (n+2)) e).1 a) := by
    rw [Fintype.prod_sum_type]
    simp [Fintype.prod_prod_type,v,readCut]
  rw [← hv,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro (⟨i,b⟩|⟨i,a⟩) _ <;> by_cases hi : i = 0 <;>
    simp [gridV,v,unmarked,measured,refineCircle,insertion,hi]
  exact event_raw _ _

theorem mask_weight :
    rawWeight (measured X p J K g f t A B n) m e =
      ((∏ a, A a ((readCut m e).1 a)) * ∏ c, B c ((readCut m e).2 c)) *
        rawWeight (unmarked X p J K g f t n) m e := by
  rw [rawWeight,mask_magnetic,mask_electric,rawWeight]
  unfold readCut
  ring

end
end PolymerGas.Thermal
