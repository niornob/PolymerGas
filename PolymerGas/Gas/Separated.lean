import PolymerGas.Gas.Resolved

/-! The two independent ordered sums before Fourier resolution. -/

namespace PolymerGas.Gas
open Contact
open scoped Classical
noncomputable section

theorem sector_factorial (r s : ℕ) :
    (Nat.factorial (r+s) : ℂ)⁻¹ * (Nat.choose (r+s) r : ℂ) =
      ((Nat.factorial r : ℂ) * (Nat.factorial s : ℂ))⁻¹ := by
  have h : (Nat.choose (r+s) r : ℂ) * (Nat.factorial r : ℂ) * (Nat.factorial s : ℂ) =
      (Nat.factorial (r+s) : ℂ) := by
    exact_mod_cast (show Nat.choose (r+s) r * Nat.factorial r * Nat.factorial s =
      Nat.factorial (r+s) by
        simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r s))
  have hn (n : ℕ) : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  apply mul_right_cancel₀ (mul_ne_zero (hn r) (hn s))
  rw [inv_mul_cancel₀ (mul_ne_zero (hn r) (hn s))]
  rw [mul_assoc, ← mul_assoc (Nat.choose (r+s) r : ℂ), h, inv_mul_cancel₀ (hn _)]

section
variable {α : Type} [Fintype α] [DecidableEq α] (P : Finset α → Prop)
  (f : {s : Finset α // P s} → ℂ)

def orderedFamilies : ℂ :=
  ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ *
    ∑ v : Fin n → α, orderTerm (fun s => if h : P s then f ⟨s,h⟩ else 0) n v

theorem families_ordered [Fintype {s : Finset α // P s}] :
    (∑ s, f s) = orderedFamilies P f := by
  let g := fun s => if h : P s then f ⟨s,h⟩ else 0
  rw [orderedFamilies, ← unordered_eq_ordered]
  have h (s) : g s = if P s then g s else 0 := by
    by_cases hs : P s <;> simp [g, hs]
  change _ = ∑ s, g s
  rw [Finset.sum_congr rfl (fun s _ => h s), restrict_sum]
  refine Finset.sum_congr (by ext x; simp) ?_
  intro s _
  simp [g, s.property]

end

set_option synthInstance.maxSize 256

theorem fixed_ordered {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (Y : Dual X) (p : ℤ)
    (q : (Y.presentation p).Cycle) (r : (X.presentation p).Cycle)
    (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
    {G : Contact (Y.cell (p+1+1))} {H : Contact (X.cell (p+1))}
    (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p q.val r.val W V =
      orderedFamilies (Good (allowed (G := G) (A := Y.bd (p+1+1)))) fun s =>
        orderedFamilies (Good (allowed (G := H) (A := X.bd p))) fun t =>
          (∏ a ∈ s.val, wtM W (Y.vartheta (p+1+1) a.val)) * (∏ b ∈ t.val, wtE V b.val) *
            phase Y p q r (assemble s).val (assemble t).val := by
  rw [families Y p q r W V hm he hw hv, ← families_ordered]
  apply Finset.sum_congr rfl
  intro s _
  rw [← families_ordered]
  exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

end
end PolymerGas.Gas
