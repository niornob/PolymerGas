import PolymerGas.Pressure.TileScores
import PolymerGas.Pressure.CommonMultiple

/-! The Hermitian limit along all multiples of the period. Mesh and spatial
indices have separate thresholds, with no restriction on their relative rates. -/

namespace PolymerGas.Pressure
open Filter Topology Cubical
open scoped Classical
noncomputable section

variable {N d p q : ℕ} [NeZero N] [NeZero q]
variable (U : ∀ i : ℕ, [NeZero i] → HermitianData (torus (ZMod N) d (q*i)) p)

def spatialPressure (β : ℝ) (i M : ℕ) :=
  if h : i = 0 then 0 else
    letI : NeZero i := ⟨h⟩
    realDensity (U i) β M

def spatialQuantum (β : ℝ) (i : ℕ) :=
  if h : i = 0 then 0 else
    letI : NeZero i := ⟨h⟩
    realQuantumDensity (U i) β

theorem hermitian_limits {r : ℕ} (hd : p+1+(r+1) = d)
    {β C s : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hu : ∀ i [NeZero i], DataBound (U i) C s)
    (hrep : ∀ i k [NeZero i] [NeZero k], i ∣ k → Repeats (U k) (U i)) :
    ∃ z : ℝ, ∃ W : ℕ → ℝ,
      Tendsto (fun t : ℕ × ℕ => spatialPressure U β t.1 t.2) atTop (𝓝 z) ∧
      Tendsto (spatialQuantum U β) atTop (𝓝 z) ∧
      TendstoUniformlyOn (spatialPressure U β) W atTop (Set.Ici 1) ∧
      Tendsto W atTop (𝓝 z) := by
  let err := fun i : ℕ => 2 * (β * siteCost d p C s * (d * (2/(↑(q*i) : ℝ))))
  have ht : Tendsto (fun i : ℕ => q*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (NeZero.pos q)) tendsto_id
  have he : Tendsto err atTop (𝓝 0) := by
    have hc : Tendsto (fun i : ℕ => (↑(q*i) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ht
    simpa [err] using ((((tendsto_const_nhds (x := (2:ℝ))).div_atTop hc).const_mul
      (d:ℝ)).const_mul (β * siteCost d p C s)).const_mul 2
  refine common_multiple_limits he ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 2)] with i hi hl
    intro k hk hv M hm
    letI : NeZero i := ⟨hi.ne'⟩
    letI : NeZero k := ⟨hk.ne'⟩
    letI : NeZero M := ⟨(show 0 < M from hm).ne'⟩
    rw [spatialPressure,spatialPressure,dif_neg hi.ne',dif_neg hk.ne']
    exact tiled_pressure (U k) (U i) hd hl hb hC hs (hu k) (hu i)
      (Nat.mul_dvd_mul_left q hv) (hrep i k hv) M
  · filter_upwards [eventually_gt_atTop 0] with i hi
    letI : NeZero i := ⟨hi.ne'⟩
    have hx : spatialPressure U β i = realDensity (U i) β := by
      funext M
      rw [spatialPressure,dif_neg hi.ne']
    rw [hx,spatialQuantum,dif_neg hi.ne']
    exact real_mesh_limit (U i) hd hb

end
end PolymerGas.Pressure
