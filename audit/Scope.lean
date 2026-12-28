import PolymerGas

/-! Independent checks on the cited input and the thermal infimum. -/
namespace PolymerGas.Review
open Filter Topology
open scoped Classical
noncomputable section

section
open Gauge
variable {N : ℕ} [Fact N.Prime] (p : ℕ)

/-- Parameterize the weight directly by the open probability. -/
def weightAt (x : ℝ) (X : Cellular (ZMod N)) (y : OpenSet X p) :=
  (∏ c, if y c then x else 1 - x) * (N : ℝ) ^ betti X p y

def lawAt (x : ℝ) (X : Cellular (ZMod N)) (y : OpenSet X p) :=
  weightAt p x X y / ∑ z, weightAt p x X z

theorem lawAt_open (t : ℝ) (X : Cellular (ZMod N)) :
    lawAt p (openProb t) X = prcm t X p := by
  funext y
  rfl

/-- The two limits of cited 6.1 at fixed interior probabilities. -/
def fixedLimits (N p : ℕ) [Fact N.Prime] : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    (x < selfDual N → Tendsto (fun n => Gauge.event (lawAt p x (middle N p n))
      (fun y => Gauge.image (middle N p n) p y ≠ ⊥)) atTop (𝓝 0)) ∧
    (selfDual N < x → Tendsto (fun n => Gauge.event (lawAt p x (middle N p n))
      (fun y => Gauge.image (middle N p n) p y = ⊤)) atTop (𝓝 1))

theorem cited_iff (ho : Odd N) : MiddleInput N p ↔ fixedLimits N p := by
  constructor
  · intro h x hx hx'
    let t := -Real.log (1-x)
    have ht : 0 < t := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have he : openProb t = x := by
      rw [openProb,show -t = Real.log (1-x) by simp [t],Real.exp_log (by linarith)]
      ring
    rw [← he]
    simp_rw [lawAt_open]
    exact ⟨h.below ho t ht,h.above ho t ht⟩
  · intro h
    have hh (t : ℝ) (ht : 0 < t) := h (openProb t)
      (by rw [openProb]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))
      (open_range t ht.le).2
    simp_rw [lawAt_open] at hh
    exact ⟨fun _ t ht => (hh t ht).1,fun _ t ht => (hh t ht).2⟩

theorem verified_fixed_limits (ho : Odd N) : fixedLimits N p :=
  (cited_iff p ho).mp (duncan_schweinhart N p)

#check verified_fixed_limits
#print verified_fixed_limits
#print axioms verified_fixed_limits

example : ¬ (openProb (Gauge.threshold 3) < selfDual 3) ∧
    ¬ (selfDual 3 < openProb (Gauge.threshold 3)) := by
  unfold Gauge.threshold selfDual
  rw [sd_identity _ (Real.sqrt_nonneg _)]
  simp
end

section
open Thermal Quantum
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I} {ρ : Op N I}

/-- Even if the class includes additional limits of randomized preparations,
the exact infimum is unchanged. No optimal circuit is assumed. -/
theorem infimum_between (hr : ∀ S, S ⊆ R S) (hρ : Density ρ)
    (T : Set (Op N I)) (h₁ : circuitMixtures N R ⊆ T)
    (h₂ : T ⊆ closure (circuitMixtures N R)) :
    sInf ((fun σ => traceNorm (ρ - σ) / 2) '' T) = circuitDistance R ρ := by
  let f := fun σ => traceNorm (ρ - σ) / 2
  have hl : ∀ x ∈ f '' T, circuitDistance R ρ ≤ x := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact distance_le_closure R hρ (h₂ hσ)
  have hn := mixtures_nonempty (N := N) hr
  apply le_antisymm
  · apply le_csInf (hn.image f)
    rintro _ ⟨σ,hσ,rfl⟩
    exact csInf_le ⟨_,hl⟩ ⟨σ,h₁ hσ,rfl⟩
  · exact le_csInf ((hn.mono h₁).image f) hl

example (hr : ∀ S, S ⊆ R S) (hρ : Density ρ) :
    sInf ((fun σ => traceNorm (ρ - σ) / 2) '' closure (circuitMixtures N R)) =
      circuitDistance R ρ :=
  infimum_between hr hρ _ subset_closure (Set.Subset.refl _)
end

section
open Point
/-- The square source threshold, expanded in the notation of the appendix. -/
example (N Δ : ℕ) (q : ℝ) :
    let γ := min 1 (-Real.log q / 8)
    let T := min 2 (q ^ (-(1:ℝ)/4))
    let η := T ^ ((1:ℝ)/Δ) - 1
    let Q := q * Real.exp (2*γ) * T
    let A₂ := (N:ℝ)*(1+η)/(1-Q)
    squareLimit N Δ q =
      η / ((N:ℝ)^4 * Real.exp (2*γ) * T) * (γ / (2*(1+(Δ:ℝ))*A₂+γ)) := by
  rfl
end

section
open Gas
/-- Meeting along a common face gives the local-row premise used for
the sector formula, even when other incidences cancel. -/
example {I J P R : Type} [CommRing R] (M : Matrix J I R) (faces : I → Set P)
    (h : ∀ i, (faces i).Nonempty)
    (face : J → P) (inc : ∀ j i, M j i ≠ 0 → face j ∈ faces i) :
    (Contact.ofClosures faces h).LocalRows M :=
  fun j i k hi hk => ⟨face j,inc j i hi,inc j k hk⟩
end

section
open Thermal Activity Cubical Quantum Pressure
variable {N D k q : ℕ} [NeZero N]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "T" n => torus (ZMod N) D ((n : ℕ)+1)

include h in
/-- The volume may choose the data, temperature, mesh and even which
of the two state families to sample. -/
theorem changing_data (hN : 2 ≤ N) {ε : ℝ} (he : 0 < N * ε)
    (ht : N * ε ≤ threshold D) (r : ℕ → ℝ) (hn : ∀ L, 0 ≤ r L)
    (hr : Tendsto (fun L : ℕ => r L/L) atTop (𝓝 0))
    (u : ∀ n : ℕ, HermitianData (T n) (k+1))
    (J β s : ℕ → ℝ)
    (hu : ∀ n, Extended N D (k+2) ε (J n) (β n) (s n))
    (hj : ∀ n a, J n ≤ ((u n).J a).re) (hk : ∀ n a, J n ≤ ((u n).K a).re)
    (hf : ∀ n b, ∑ j, ‖(u n).f b j‖ ≤ s n) (hg : ∀ n b, ∑ j, ‖(u n).g b j‖ ≤ s n)
    (ρ : ∀ n : ℕ, Op N ((T n).cell (((k+1:ℕ):ℤ)+1)))
    (hρ : ∀ n, ρ n = gibbsState (T n) (k+1) (u n).J (u n).K (u n).g (u n).f (β n) ∨
      ∃ M : ℕ, ⌊β n / duration ε (J n)⌋₊ ≤ M ∧
        ρ n = symState (T n) (k+1) (u n).J (u n).K (u n).g (u n).f (β n) M) :
    Tendsto (fun n => circuitDistance (I := (T n).cell (((k+1:ℕ):ℤ)+1))
      (tube ⌊r (n+1)⌋₊) (ρ n)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hl := thermal_separation h hN he ht (fun L => ⌊r L⌋₊) (range_sublinear r hn hr) hd
  filter_upwards [tendsto_add_atTop_nat 1 |>.eventually hl] with n hh
  rw [Real.dist_eq]
  obtain ⟨hG,hM⟩ := hh (u n) (J n) (β n) (s n) (hu n) (hj n) (hk n) (hf n) (hg n)
  rcases hρ n with h1 | ⟨M,hm,h1⟩
  · rw [h1]
    exact hG
  · rw [h1]
    exact hM M hm
end

end
end PolymerGas.Review

#check PolymerGas.Review.weightAt
#print PolymerGas.Review.weightAt
#check PolymerGas.Review.lawAt
#print PolymerGas.Review.lawAt
#check PolymerGas.Review.fixedLimits
#print PolymerGas.Review.fixedLimits
#check PolymerGas.Review.lawAt_open
#print PolymerGas.Review.lawAt_open
#print axioms PolymerGas.Review.lawAt_open
#check PolymerGas.Review.cited_iff
#print PolymerGas.Review.cited_iff
#print axioms PolymerGas.Review.cited_iff
#check PolymerGas.Review.infimum_between
#print PolymerGas.Review.infimum_between
#print axioms PolymerGas.Review.infimum_between
#check PolymerGas.Review.changing_data
#print PolymerGas.Review.changing_data
#print axioms PolymerGas.Review.changing_data
