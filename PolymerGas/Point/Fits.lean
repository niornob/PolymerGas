import PolymerGas.Point.FamilyTrace

/-! The two source powers and the binary mark encode the three edge constraints separately. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

def suits (m : Mark N) (z : EdgeHistory N M) :=
  (z ≠ emptyHistory (Slots M) N ↔ m ≠ 0) ∧ shiftPower z = m.2.1 ∧ clockPower z = m.2.2

def Fits (x : Field X) (u : ZMod M → Layer X) :=
  (∀ a, ∑ i, starAt X u a i = labels X x a) ∧
  ∀ b, suits (x (.inr (.inl b))) (edgeAt X u b)

omit [NeZero N] in
theorem suits_zero (z : EdgeHistory N M) : suits 0 z ↔ z = emptyHistory (Slots M) N := by
  constructor
  · intro h
    exact by_contra fun hn => h.1.mp hn rfl
  · rintro rfl
    exact ⟨iff_of_false (not_not.mpr rfl) (not_not.mpr rfl),inactive_powers⟩

omit [NeZero N] in
theorem fits_iff (x : Field X) (u : ZMod M → Layer X) :
    Fits X x u ↔ aggregate X u = powersOf X x ∧ charge X u = labels X x ∧ active X u = edgesOf X x := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨Prod.ext (funext fun b => (xi_at X u b).trans (k b).2.1)
      (funext fun b => (nu_at X u b).trans (k b).2.2),
      funext fun a => (charge_at X u a).trans (h a),?_⟩
    ext b
    simp only [mem_active,edgesOf,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (k b).1
  · rintro ⟨hp,hl,he⟩
    constructor
    · intro a
      rw [← charge_at,hl]
    · intro b
      refine ⟨?_,(xi_at X u b).symm.trans (congrFun (congrArg Prod.fst hp) b),
        (nu_at X u b).symm.trans (congrFun (congrArg Prod.snd hp) b)⟩
      rw [← mem_active,he,edgesOf,Finset.mem_filter]
      simp

theorem field_sum (M : ℕ) [NeZero M] (x : Field X) :
    fieldWeight X β J K g f M x =
      ∑ u : ZMod M → Layer X, if Fits X x u then spatialWeight X β J K g f u (flux X x) else 0 := by
  unfold fieldWeight grouped
  exact Finset.sum_congr rfl fun u _ => by simp [fixedWeight,fits_iff,ite_and]

end
end PolymerGas.Point
