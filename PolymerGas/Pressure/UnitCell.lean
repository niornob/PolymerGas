import PolymerGas.Pressure.HermitianLimits

/-! Pull back one oriented unit cell along coordinate reduction.
This gives a concrete periodic family at every multiple of the period. -/

namespace PolymerGas.Pressure
open Filter Topology Cubical
open scoped Classical
noncomputable section

variable {N d L l p q : ℕ} [NeZero N] [NeZero q]

def periodCell (q : ℕ) {n : ℤ} (x : Cell d L n) : Cell d q n :=
  ⟨(fun j => ↑(x.val.1 j).val,x.val.2),x.property⟩

omit [NeZero q] in
theorem fit_period [NeZero l] {n : ℤ} (h : q ∣ l)
    (k : BoxIndex d L l) (x : Cell d l n) :
    periodCell q (fitCell (k,x)) = periodCell q x := by
  refine Subtype.ext (Prod.ext (funext fun j => ?_) rfl)
  change (↑(fitVertex k x.val.1 j).val : ZMod q) = ↑(x.val.1 j).val
  rw [fit_val,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr h,mul_zero,zero_add]

variable (u : HermitianData (torus (ZMod N) d q) p)

def periodicData (i : ℕ) [NeZero i] : HermitianData (torus (ZMod N) d (q*i)) p where
  J a := u.J (periodCell q a)
  K c := u.K (periodCell q c)
  g b := u.g (periodCell q b)
  f b := u.f (periodCell q b)
  realJ _ := u.realJ _
  realK _ := u.realK _
  shift _ := u.shift _
  clock _ := u.clock _

omit [NeZero N] in
theorem periodic_repeats (i k : ℕ) [NeZero i] [NeZero k] :
    Repeats (periodicData u k) (periodicData u i) := by
  constructor <;> intro t x <;> simp only [periodicData,fit_period (dvd_mul_right q i)]

theorem periodic_bound {C s : ℝ} (h : DataBound u C s) (i : ℕ) [NeZero i] :
    DataBound (periodicData u i) C s :=
  ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ => h.2.2 _⟩

theorem periodic_hermitian_limits {r : ℕ} (hd : p+1+(r+1) = d)
    {β C s : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s) (h : DataBound u C s) :
    ∃ z : ℝ, ∃ W : ℕ → ℝ,
      Tendsto (fun t : ℕ × ℕ => spatialPressure (periodicData u) β t.1 t.2) atTop (𝓝 z) ∧
      Tendsto (spatialQuantum (periodicData u) β) atTop (𝓝 z) ∧
      TendstoUniformlyOn (spatialPressure (periodicData u) β) W atTop (Set.Ici 1) ∧
      Tendsto W atTop (𝓝 z) :=
  hermitian_limits (periodicData u) hd hb hC hs (periodic_bound u h)
    (fun i k _ _ _ => periodic_repeats u i k)

end
end PolymerGas.Pressure
