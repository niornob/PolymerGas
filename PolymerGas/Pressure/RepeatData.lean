import PolymerGas.Pressure.MultiplePressure
import PolymerGas.Pressure.FitMargin

/-! Repetition preserves the orientation of every cell. The same relation
holds after the common cuts. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)
variable [NeZero l] (w : HermitianData (torus (ZMod N) d l) p)

structure Repeats : Prop where
  lower : ∀ (k : BoxIndex d L l) a, u.J (fitCell (k,a)) = w.J a
  upper : ∀ (k : BoxIndex d L l) c, u.K (fitCell (k,c)) = w.K c
  shift : ∀ (k : BoxIndex d L l) b, u.g (fitCell (k,b)) = w.g b
  clock : ∀ (k : BoxIndex d L l) b, u.f (fitCell (k,b)) = w.f b

theorem fit_cut {a n : ℕ} (k : BoxIndex d L l) (x : Cell d l n) :
    fitCell (k,x) ∈ cutCells d L l a n ↔ x ∈ cutCells d l l a n := by
  rw [mem_cutCells,mem_cutCells]
  exact not_congr (fit_margin k x.val.1)

omit [NeZero N] in
theorem Repeats.cut (h : Repeats u w) : Repeats (cutData u l) (cutData w l) := by
  constructor
  · intro k a
    exact if_congr (fit_cut (a := 1) (n := p) k a) rfl (h.lower k _)
  · intro k c
    exact if_congr (fit_cut (a := 1) (n := p+2) k c) rfl (h.upper k _)
  · intro k b
    exact if_congr (fit_cut (a := 0) (n := p+1) k b) rfl (h.shift k _)
  · intro k b
    exact if_congr (fit_cut (a := 0) (n := p+1) k b) rfl (h.clock k _)

omit [NeZero N] in
theorem retained_lower (a : (torus (ZMod N) d l).cell p) (h : (cutData w l).J a ≠ 0) :
    a.val.1 ∈ boxPoints d l l 1 := by
  by_contra hn
  exact h (if_pos ((mem_cutCells (n := p) (a := 1) a).mpr hn))

omit [NeZero N] in
theorem retained_upper (c : (torus (ZMod N) d l).cell (p+1+1)) (h : (cutData w l).K c ≠ 0) :
    c.val.1 ∈ boxPoints d l l 1 := by
  by_contra hn
  exact h (if_pos ((mem_cutCells (n := p+2) (a := 1) c).mpr hn))

end
end PolymerGas.Pressure
