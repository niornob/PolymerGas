import PolymerGas.Percolation.PeriodAction

/-! Over an odd prime field the span of any nonzero invariant family
contains every coordinate line. Only the isolation step needs oddness. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section
variable {N d : ℕ} [Fact N.Prime] {r : ℤ}
local notation "R" => ZMod N
local notation "V" => (Directions d r → R)

theorem odd_two_ne_zero (ho : Odd N) : (2 : R) ≠ 0 := by
  have hn := (Fact.out : N.Prime).two_le
  obtain ⟨k,hk⟩ := ho
  have h := ZMod.val_natCast_of_lt (by omega : 2 < N)
  intro he
  have hx : ((2:ℕ) : R) = 0 := by simpa using he
  rw [hx, ZMod.val_zero] at h
  omega

theorem span_preserved {A : Set V} (g : V →ₗ[R] V) (h : ∀ v ∈ A, g v ∈ A)
    {v : V} (hv : v ∈ Submodule.span R A) : g v ∈ Submodule.span R A := by
  have hs : Submodule.span R A ≤ (Submodule.span R A).comap g :=
    Submodule.span_le.mpr fun x hx => Submodule.subset_span (h x hx)
  exact hs hv

theorem isolate_axis (ho : Odd N) {A : Set V}
    (hs : ∀ j v, v ∈ A → reflectVector j v ∈ A)
    {v : V} (hv : v ∈ A) (T : Directions d r) (ht : v T ≠ 0) :
    ∃ w ∈ Submodule.span R A, w T ≠ 0 ∧ ∀ U, U ≠ T → w U = 0 := by
  let W := Submodule.span R A
  have step (s : Finset (Fin d)) (h : ∀ i ∈ s, i ∉ T.val) :
      ∃ w ∈ W, w T ≠ 0 ∧ ∀ U : Directions d r, ∀ i ∈ s, i ∈ U.val → w U = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,Submodule.subset_span hv,ht,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨w,hw,hT,hu⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine ⟨w + reflectVector j w, W.add_mem hw (span_preserved _ (hs j) hw), ?_, ?_⟩
      · have hj := h j (Finset.mem_insert_self _ _)
        simpa [reflectVector, reflectSign, hj, two_mul] using mul_ne_zero (odd_two_ne_zero ho) hT
      · intro U i hi hiu
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [reflectVector, reflectSign, hiu]
        · simp [reflectVector, hu U i hi hiu]
  obtain ⟨w,hw,hT,hu⟩ := step T.valᶜ (by simp)
  refine ⟨w,hw,hT,?_⟩
  intro U hne
  by_contra hn
  apply hne
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (Int.ofNat_inj.mp (T.property.trans U.property.symm)).le
  intro i hi
  by_contra hit
  exact hn (hu U i (Finset.mem_compl.mpr hit) hi)

theorem orbit_span (ho : Odd N) {A : Set V}
    (hs : ∀ j v, v ∈ A → reflectVector j v ∈ A)
    (hp : ∀ σ v, v ∈ A → permVector σ v ∈ A)
    {v : V} (hv : v ∈ A) (hne : v ≠ 0) : Submodule.span R A = ⊤ := by
  obtain ⟨T,hT⟩ : ∃ T, v T ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨w,hw,ht,hu⟩ := isolate_axis ho hs hv T hT
  let W := Submodule.span R A
  have hall (U : Directions d r) (x : R) : Pi.single U x ∈ W := by
    obtain ⟨σ,hσ⟩ := match_axes T.val U.val (Int.ofNat_inj.mp (T.property.trans U.property.symm))
    have he : permDir σ T = U := Subtype.ext hσ
    subst U
    let z := permVector σ w
    have hz : z ∈ W := span_preserved _ (hp σ) hw
    have h0 : z (permDir σ T) ≠ 0 := by
      rw [show z = permVector σ w from rfl, permVector_at]
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one (axisSign_sq _ _ _)) ht
    have hsingle : Pi.single (permDir σ T) x = (x / z (permDir σ T)) • z := by
      funext U
      by_cases h : U = permDir σ T
      · subst U
        simp [div_mul_cancel₀ _ h0]
      · have h' : permDir σ.symm U ≠ T := by
          intro hh
          apply h
          rw [← hh]
          exact (permDir_inverse σ.symm U).symm
        rw [Pi.single_eq_of_ne h, Pi.smul_apply]
        have hz' : z U = 0 := by simp [z,permVector,hu _ h']
        rw [hz',smul_zero]
    rw [hsingle]
    exact W.smul_mem _ hz
  apply top_unique
  intro x _
  have hx : (∑ U, Pi.single U (x U)) = x := by
    funext T
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx]
  exact W.sum_mem fun U _ => hall U (x U)

end
end PolymerGas.Gauge
