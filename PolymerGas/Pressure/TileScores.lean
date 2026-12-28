import PolymerGas.Pressure.RepeatData
import PolymerGas.Pressure.FitEntry
import PolymerGas.Pressure.SplitScore

/-! On a repeated tiling the two cut scores split, so the common-multiple
pressure comparison has no remaining hypotheses about factorization. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)
variable [NeZero l] (w : HermitianData (torus (ZMod N) d l) p)

theorem cut_scores (hv : l ∣ L) (h : Repeats u w) :
    SplitScores (cutData u l) (cutData w l) (tileEquiv d hv (p+1)) := by
  have hh := Repeats.cut u w h
  constructor
  · intro x
    refine split_score (tileEquiv d hv (p+1)) (tileEquiv d hv (p+2))
      (cutData u l).K (cutData w l).K (cutData u l).f (cutData w l).f
      (fun c b => entry (ZMod N) b.val c.val) (fun c b => entry (ZMod N) b.val c.val)
      hh.upper hh.clock ?_ x
    intro k c hc j b
    simpa only [eq_comm (a := k) (b := j)] using
      (fit_entry (ZMod N) (b := k) (c := j) (x := c) (y := b) (.inl (retained_upper w c hc)))
  · intro x
    refine split_score (tileEquiv d hv (p+1)) (tileEquiv d hv p)
      (cutData u l).J (cutData w l).J (cutData u l).g (cutData w l).g
      (fun a b => entry (ZMod N) a.val b.val) (fun a b => entry (ZMod N) a.val b.val)
      hh.lower hh.shift ?_ x
    intro k a ha j b
    have he := fit_entry (ZMod N) (b := j) (c := k) (x := b) (y := a)
      (.inr (retained_lower w a ha))
    by_cases hj : j = k <;> simpa only [hj,if_true,if_false] using he

theorem tiled_pressure {r : ℕ} (hd : p+1+(r+1) = d) (hl : 2 ≤ l)
    {β C s : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hu : DataBound u C s) (hw : DataBound w C s) (hv : l ∣ L)
    (h : Repeats u w) (M : ℕ) [NeZero M] :
    dist (realDensity w β M) (realDensity u β M) ≤
      2 * (β * siteCost d p C s * (d * (2/(l:ℝ)))) :=
  multiple_pressure u w hd hl hb hC hs hu hw hv (cut_scores u w hv h) M

end
end PolymerGas.Pressure
