import PolymerGas.Cubical.Prism

/-! Split closed cochains into horizontal slices and the sum over slabs.
The signs use the last coordinate as in the product boundary. -/

namespace PolymerGas.Cubical

variable {d L : ℕ} {R : Type} [CommRing R]

theorem diff_add (f g : Cube d L → R) (c : Cube d L) :
    diff (fun a => f a + g a) c = diff f c + diff g c := by
  unfold diff
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem diff_sum {ι : Type} (s : Finset ι) (f : ι → Cube d L → R) (c : Cube d L) :
    diff (fun a => ∑ i ∈ s, f i a) c = ∑ i ∈ s, diff (f i) c := by
  unfold diff
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem diff_parity (f : Cube d L → R) (c : Cube d L) :
    diff (fun a => (-1 : R)^a.2.card * f a) c = -((-1 : R)^c.2.card) * diff f c := by
  unfold diff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ c.2
  · have hs : (-1 : R)^(c.2.erase i).card = -((-1 : R)^c.2.card) := by
      conv_rhs => rw [← Finset.card_erase_add_one hi, pow_succ, mul_neg_one, neg_neg]
    change _ * ((-1 : R)^(c.2.erase i).card * _ - (-1 : R)^(c.2.erase i).card * _) = _
    rw [hs, ← mul_sub, mul_left_comm]
  · simp [coeff, hi]

def slice (f : Cube (d+1) L → R) (n : ZMod L) (c : Cube d L) := f (prism c n false)
def slab (f : Cube (d+1) L → R) (n : ZMod L) (c : Cube d L) := f (prism c n true)

theorem slice_closed (f : Cube (d+1) L → R) (hf : ∀ c, diff f c = 0)
    (n : ZMod L) (c : Cube d L) : diff (slice f n) c = 0 :=
  (diff_horizontal f c n).symm.trans (hf _)

theorem slab_diff (f : Cube (d+1) L → R) (hf : ∀ c, diff f c = 0)
    (n : ZMod L) (c : Cube d L) :
    diff (slab f n) c = -((-1 : R)^c.2.card) * (slice f (n+1) c - slice f n c) := by
  rw [neg_mul, eq_neg_iff_add_eq_zero]
  exact (diff_vertical f c n).symm.trans (hf _)

variable [NeZero L]

def slabSum (f : Cube (d+1) L → R) (c : Cube d L) := ∑ n, slab f n c

theorem slab_closed (f : Cube (d+1) L → R) (hf : ∀ c, diff f c = 0)
    (c : Cube d L) : diff (slabSum f) c = 0 := by
  unfold slabSum
  rw [diff_sum]
  simp_rw [slab_diff f hf]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h : ∑ n, slice f (n+1) c = ∑ n, slice f n c :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  rw [h, sub_self, mul_zero]

end PolymerGas.Cubical
