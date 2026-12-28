import PolymerGas.Cubical.Mask
import PolymerGas.Gas.Affine

/-! Local exactness on cochains implies a filling supported on the
chosen cells. Restrict the columns before applying the character test. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} {p : ℤ}

def Supported {A R : Type} [Zero R] (P : A → Prop) (z : A → R) : Prop :=
  ∀ a, z a ≠ 0 → P a

def LocalExact {R : Type} [CommRing R] (Y : Cellular R) (q : ℤ)
    (P : Y.cell (q+1) → Prop) (Q : Y.cell (q+1+1) → Prop) : Prop :=
  ∀ w : Y.Col (q+1), (∀ c, Q c → Y.d (q+1) w c = 0) →
    ∃ h : Y.Col q, ∀ b, P b → Y.d q h b = w b

theorem fill_of_orthogonal (Q : X.cell (p+1) → Prop) (z : X.Col p)
    (horth : ∀ w : X.Col p, (∀ c, Q c → X.d p w c = 0) → w ⬝ᵥ z = 0) :
    ∃ y : X.Col (p+1), Supported Q y ∧ X.boundary p y = z := by
  let D := (mask (ZMod N) Q).comp (X.d p)
  let B := (X.boundary p).comp (mask (ZMod N) Q)
  have h (x y) : D x ⬝ᵥ y = x ⬝ᵥ B y := by
    unfold D B
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mask_dot, X.stokes]
  have he (w) (hw : D w = 0) : w ⬝ᵥ z = 0 := horth w ((mask_zero Q _).mp hw)
  obtain ⟨y,hy⟩ := (Gas.annihilator D B h z).mp he
  refine ⟨mask (ZMod N) Q y, ?_, hy⟩
  intro c hc
  by_contra hn
  exact hc (if_neg hn)

theorem supported_filling {P : X.cell (p+1) → Prop} {Q : X.cell (p+1+1) → Prop}
    (exactOn : LocalExact X p P Q) (z : X.Col (p+1)) (hz : X.boundary p z = 0)
    (hs : Supported P z) :
    ∃ y : X.Col (p+1+1), Supported Q y ∧ X.boundary (p+1) y = z := by
  apply fill_of_orthogonal (X := X) (p := p+1) Q z
  intro w hw
  obtain ⟨g,hg⟩ := exactOn w hw
  have hzero : X.d p g ⬝ᵥ z = 0 := by rw [X.stokes, hz, dotProduct_zero]
  refine Eq.trans ?_ hzero
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : z b = 0
  · simp [hb]
  · rw [hg b (hs b hb)]

end
end PolymerGas.Cubical
