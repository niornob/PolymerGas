import PolymerGas.Cubical.Cylinder
import PolymerGas.Cubical.Segment

/-! On a proper interval the vertical component can be integrated
without leaving a wrapping term, including for degree one. -/

namespace PolymerGas.Cubical
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R)
    (K : ∀ q : ℤ, X.cell q → Prop) (p : ℤ) {M : ℕ} [NeZero M]

def strip (I : Segment M) : Spacetime.Cell X p M → Prop :=
  cylinder X K p I.vertex I.edge

def along (I : Segment M) (w : Spacetime.Col X (p+1) M) (n : ZMod M) : X.Col (p+1) :=
  (-1 : R)^(p+1).natAbs •
    ∑ t ∈ Finset.range (n-I.start).val, vert X (p+1) w (I.start+t)

omit [NeZero M] in
theorem along_apply (I : Segment M) (w : Spacetime.Col X (p+1) M) (n : ZMod M)
    (a : X.cell (p+1)) :
    along X p I w n a = (-1 : R)^(p+1).natAbs *
      pathSum I.start (fun i => vert X (p+1) w i a) n := by
  rw [along, Pi.smul_apply, Finset.sum_apply]
  rfl

theorem along_step (I : Segment M) (w : Spacetime.Col X (p+1) M) (n : ZMod M)
    (he : I.edge n) (a : X.cell (p+1)) :
    (-1 : R)^(p+1).natAbs * (along X p I w (n+1) a - along X p I w n a) =
      vert X (p+1) w n a := by
  rw [along_apply, along_apply, ← mul_sub, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul, path_edge I _ he]

theorem along_diff (I : Segment M) (w : Spacetime.Col X (p+1) M) (n : ZMod M)
    (hn : I.vertex n) (b : X.cell (p+1+1))
    (hw : ∀ i, I.edge i → D X (p+1) M w (.inr (i,b)) = 0) :
    X.d (p+1) (along X p I w n) b =
      hor X (p+1) w n b - hor X (p+1) w I.start b := by
  rw [along, map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum,
    ← path_gradient I.start (fun i => hor X (p+1) w i b) n]
  unfold pathSum arc
  apply Finset.sum_congr rfl
  intro t ht
  rw [closed_slab X p w _ b (hw _ (I.before hn (Finset.mem_range.mp ht))),
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem interval_exact (I : Segment M)
    (ha : LocalExact X (p+1) (K (p+1+1)) (K (p+1+1+1))) :
    LocalExact (product X M) p (strip X K (p+1) I) (strip X K (p+1+1) I) := by
  intro w hw
  have hc : ∀ c, K (p+1+1+1) c → X.d (p+1+1) (hor X (p+1) w I.start) c = 0 := by
    intro c h
    have e := hw (.inl (I.start,c)) ⟨I.first,h⟩
    rw [product_d, D_horizontal] at e
    exact e
  obtain ⟨g,hg⟩ := ha _ hc
  let h (n : ZMod M) := g + along X p I w n
  refine ⟨levels X p h 0, ?_⟩
  rintro (⟨n,b⟩ | ⟨n,a⟩) ⟨hn,hK⟩
  · have hs (i) (hi : I.edge i) : D X (p+1) M w (.inr (i,b)) = 0 := by
      rw [← product_d]
      exact hw (.inr (i,b)) ⟨hi,hK⟩
    rw [product_d, D_horizontal]
    change X.d (p+1) (g + along X p I w n) b = hor X (p+1) w n b
    rw [map_add, Pi.add_apply, hg b hK, along_diff X p I w n hn b hs, add_comm (hor X (p+1) w I.start b), sub_add_cancel]
  · rw [product_d, D_vertical]
    change X.d p 0 a + (-1 : R)^(p+1).natAbs *
      ((g a + along X p I w (n+1) a) - (g a + along X p I w n a)) = vert X (p+1) w n a
    rw [map_zero, Pi.zero_apply, zero_add, add_sub_add_left_eq_sub, along_step X p I w n hn]

end
end PolymerGas.Cubical
