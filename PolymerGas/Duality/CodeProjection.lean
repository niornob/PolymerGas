import PolymerGas.Duality.Resolution

/-! The zero-syndrome projector fixes exactly the code. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {A I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem fixed_pair {U V : Matrix I I ℂ} (hu : U * U = U) (hv : V * V = V)
    (hc : Commute U V) (w : I → ℂ) :
    (U * V) *ᵥ w = w ↔ U *ᵥ w = w ∧ V *ᵥ w = w := by
  constructor
  · intro h
    constructor
    · calc
        _ = U *ᵥ ((U * V) *ᵥ w) := by rw [h]
        _ = w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hu, h]
    · calc
        _ = V *ᵥ ((U * V) *ᵥ w) := by rw [h]
        _ = w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc, hv, h]
  · rintro ⟨h,k⟩
    rw [← mulVec_mulVec, k, h]

theorem fixed_list (F : A → Matrix I I ℂ) (hi : ∀ i, F i * F i = F i)
    (hc : ∀ i j, Commute (F i) (F j)) (w : I → ℂ) (l : List A) :
    (l.map F).prod * (l.map F).prod = (l.map F).prod ∧
      ((l.map F).prod *ᵥ w = w ↔ ∀ i ∈ l, F i *ᵥ w = w) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : Commute (F a) (l.map F).prod := by
      apply Commute.list_prod_right
      intro U hU
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
      exact hc _ _
    rw [List.map_cons, List.prod_cons]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (l.map F).prod, ← he.eq,
        Matrix.mul_assoc (F a) (l.map F).prod, ih.1, ← Matrix.mul_assoc, hi]
    · rw [fixed_pair (hi a) ih.1 he, ih.2, List.forall_mem_cons]

theorem joint_zero_fixed [Fintype A] (U : A → Matrix I I ℂ)
    (hp : ∀ a, U a ^ N = 1) (hc : ∀ i j, Commute (U i) (U j)) (v : I → ℂ) :
    joint U (0 : A → ZMod N) *ᵥ v = v ↔ ∀ i, average N (U i) *ᵥ v = v := by
  have he (i : A) : spectral (U i) (0 : ZMod N) = average N (U i) := by
    simp [spectral, average, AddChar.map_zero_eq_one]
  have hcomm (i j : A) : Commute (average N (U i)) (average N (U j)) := by
    rw [← he, ← he]
    exact spectral_commute (hc i j) _ _
  simp only [joint, Pi.zero_apply, he]
  simpa only [Finset.mem_toList, Finset.mem_univ, forall_const] using
    (fixed_list (fun i => average N (U i)) (fun i => average_idempotent _ (hp i))
      hcomm v Finset.univ.toList).2

namespace SpatialPair

variable {X Y : Cellular (ZMod N)} {p s : ℕ} (P : SpatialPair X Y p s)

include P in
theorem code_fixed (v : State X p) : syndrome X p 0 0 *ᵥ v = v ↔ v ∈ code X p := by
  have he := P.electric_product 0 0
  have hm := magnetic_product X p 0 0
  rw [if_pos rfl] at he hm
  rw [syndrome, fixed_pair he hm (outcomes_commute (X := X) (p := p) 0 0),
    code_iff_projectors]
  have hs (a : X.cell p) : Quantum.star X p a ^ N = 1 := shift_period _
  have ht (c : X.cell (p+1+1)) : plaquette X p c ^ N = 1 := clock_period _
  exact and_congr
    (joint_zero_fixed (Quantum.star X p) hs (stars_commute (X := X) (p := p)) v)
    (joint_zero_fixed (plaquette X p) ht (plaquettes_commute (X := X) (p := p)) v)

theorem D_code : P.D (syndrome X p 0 0) = syndrome Y s 0 0 :=
  P.D_syndrome 0 0

end SpatialPair
end
end PolymerGas.Duality
