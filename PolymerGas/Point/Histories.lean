import PolymerGas.Point.Normalized

/-! Separate the star and source histories without identifying positive orders of net power zero. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (u : ZMod M → Layer X)

def starAt (a : X.cell 0) (i : ZMod M) := (u i).1 a

def histories (M : ℕ) :
    (ZMod M → Layer X) ≃
      (X.cell 0 → ZMod M → ZMod N) × (X.cell ((0:ℤ)+1) → EdgeHistory N M) where
  toFun v := (starAt X v, edgeAt X v)
  invFun p i := (fun a => p.1 a i, fun b => p.2 b (.inl i), fun b => p.2 b (.inr i))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext b s
    cases s <;> rfl

def active := Finset.univ.filter fun b => edgeAt X u b ≠ emptyHistory (Slots M) N

def occupied {I : Type} [Fintype I] (l : I → ZMod N) := Finset.univ.filter fun a => l a ≠ 0

def touched (E : Finset (X.cell ((0:ℤ)+1))) :=
  E.biUnion fun b => Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0

omit [NeZero N] in
theorem charge_at (a : X.cell 0) : charge X u a = ∑ i, starAt X u a i := by
  simp [charge,starAt,Finset.sum_apply]

omit [NeZero N] in
theorem xi_at (b : X.cell ((0:ℤ)+1)) : xi X u b = shiftPower (edgeAt X u b) := by
  simp [xi,shiftPower,edgeAt,exponent,Finset.sum_apply]

omit [NeZero N] in
theorem nu_at (b : X.cell ((0:ℤ)+1)) : nu X u b = clockPower (edgeAt X u b) := by
  simp [nu,clockPower,edgeAt,exponent,Finset.sum_apply]

omit [NeZero N] in
theorem mem_active (b : X.cell ((0:ℤ)+1)) :
    b ∈ active X u ↔ edgeAt X u b ≠ emptyHistory (Slots M) N := by simp [active]

omit [NeZero N] in
theorem outside_active {b : X.cell ((0:ℤ)+1)} (h : b ∉ active X u) :
    xi X u b = 0 ∧ nu X u b = 0 := by
  rw [mem_active,not_not] at h
  rw [xi_at,nu_at,h]
  exact inactive_powers

omit [NeZero N] in
theorem untouched_iff (c : X.cell ((0:ℤ)+1+1)) :
    untouched X u c ↔ c ∉ touched X (active X u) := by
  simp only [untouched,touched,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,mem_active]
  constructor
  · rintro h ⟨b,hb,hc⟩
    exact hb (h b hc)
  · intro h b hc
    by_contra hb
    exact h ⟨b,hb,hc⟩

end
end PolymerGas.Point
