import PolymerGas.Gas.Mixed
import PolymerGas.Gas.Sectors

/-! Proposition 3.3, including the sum over ordered tuples of both species. -/

namespace PolymerGas.Gas
open Contact ZMod
open scoped Classical
noncomputable section

section

variable {I J I' J' R : Type} [CommRing R] [Fintype I] [Fintype I']
  {G : Contact I} {H : Contact I'} {A : Matrix J I R} {B : Matrix J' I' R}

def allowed (i j : G.Polymer A) := G.Apart i.val j.val

theorem allowed_symm : Symmetric (allowed (G := G) (A := A)) := by
  intro i j h x y hx hy he
  exact h y x hy hx (G.symm he)

theorem allowed_irrefl (i : G.Polymer A) : ¬ allowed i i :=
  G.not_apart_self i.property.2.1

variable [Fintype (G.Polymer A)] [Fintype (H.Polymer B)]
  (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ) (pair : G.Polymer A → H.Polymer B → ℂ)

def ordered : ℂ :=
  ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ * ∑ u, tupleTerm allowed allowed w v pair n u

theorem separated_eq_ordered [Fintype (G.Family A)] [Fintype (H.Family B)] :
    separated w v pair = ordered w v pair := by
  letI : Fintype {s : Finset (G.Polymer A) // Good allowed s} :=
    inferInstanceAs (Fintype (G.Family A))
  letI : Fintype {s : Finset (H.Polymer B) // Good allowed s} :=
    inferInstanceAs (Fintype (H.Family B))
  exact mixed_ordered allowed allowed w v pair allowed_symm allowed_symm allowed_irrefl allowed_irrefl

end

variable {N : ℕ} [Fact N.Prime] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)
  (F : Link (Y.intersections p))
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  (G : Contact (Y.cell (p+1+1))) (H : Contact (X.cell (p+1)))

set_option synthInstance.maxSize 256

def orderedSector (l : Module.Dual (ZMod N) (Y.presentation p).H)
    (k : Module.Dual (ZMod N) (X.presentation p).H) : ℂ :=
  stdAddChar (-(F.form a b)) *
    ordered (G := G) (H := H) (A := Y.bd (p+1+1)) (B := X.bd p)
      (activityM F.form b asCycle (l.comp (Y.presentation p).proj)
        (fun i => wtM W (Y.vartheta (p+1+1) i.val)))
      (activityE F.form a asCycle (k.comp (X.presentation p).proj) (fun j => wtE V j.val))
      (cross F.form asCycle asCycle)

attribute [local instance] magneticDual electricDual

theorem sector_ordered (l : Module.Dual (ZMod N) (Y.presentation p).H)
    (k : Module.Dual (ZMod N) (X.presentation p).H) :
    sector Y p a b F W V G H l k = orderedSector Y p a b F W V G H l k := by
  rw [sector, orderedSector, separated_eq_ordered]

/-- Proposition 3.3. The background character and background linking constant
are separate, and the total tuple length supplies a single factorial. -/
theorem fourier_resolved (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p a.val b.val W V =
      ((Fintype.card (Module.Dual (ZMod N) (Y.presentation p).H) : ℂ) *
        (Fintype.card (Module.Dual (ZMod N) (X.presentation p).H) : ℂ))⁻¹ *
      ∑ l : Module.Dual (ZMod N) (Y.presentation p).H,
        ∑ k : Module.Dual (ZMod N) (X.presentation p).H,
          stdAddChar (-l ((Y.presentation p).proj a) - k ((X.presentation p).proj b)) *
            orderedSector Y p a b F W V G H l k := by
  rw [unordered_resolution Y p a b F W V G H hm he hw hv]
  simp_rw [sector_ordered]

end
end PolymerGas.Gas
