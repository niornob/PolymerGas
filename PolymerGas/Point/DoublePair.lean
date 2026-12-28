import PolymerGas.Point.DoubleExchange
import PolymerGas.Point.DoubleSwap

/-! The fixed-region involution sends a separated pair to its union and a vacuum copy. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

def doubleEntry (x : Field X) (a : DoubleHistory X M) :=
  if DoubleFits X x a then doubleWeightLocal X β J K g f a.1 a.2 else 0

def doubleSum (M : ℕ) [NeZero M] (x : Field X) :=
  ∑ a : DoubleHistory X M, doubleEntry X β J K g f x a

theorem double_entry_pair (x y : Field X) (a b : DoubleHistory X M)
    {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y) :
    doubleEntry X β J K g f x a * doubleEntry X β J K g f y b =
    doubleEntry X β J K g f (x+y) (doubleMix X x a b) *
      doubleEntry X β J K g f 0 (doubleMix X x b a) := by
  have he := double_mix_fits X x y hG ha a b
  by_cases h : DoubleFits X x a ∧ DoubleFits X y b
  · obtain ⟨hu,hv⟩ := he.mp h
    simp only [doubleEntry,if_pos h.1,if_pos h.2,if_pos hu,if_pos hv]
    exact double_swap X β J K g f x y a.1 b.1 a.2 b.2 hG ha h.1.1 h.2.1
  · have hz (z t : Field X) (c d : DoubleHistory X M) (hn : ¬ (DoubleFits X z c ∧ DoubleFits X t d)) :
        doubleEntry X β J K g f z c * doubleEntry X β J K g f t d = 0 := by
      by_cases hc : DoubleFits X z c
      · simp [doubleEntry,show ¬ DoubleFits X t d from fun hd => hn ⟨hc,hd⟩]
      · simp [doubleEntry,hc]
    rw [hz _ _ _ _ h,hz _ _ _ _ (mt he.mpr h)]

theorem double_pair (M : ℕ) [NeZero M] (x y : Field X)
    {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y) :
    doubleSum X β J K g f M x * doubleSum X β J K g f M y =
      doubleSum X β J K g f M (x+y) * doubleSum X β J K g f M 0 := by
  letI : Fintype (DoubleHistory X M) := inferInstance
  have he (z t : Field X) : doubleSum X β J K g f M z * doubleSum X β J K g f M t =
      ∑ a : DoubleHistory X M × DoubleHistory X M,
        doubleEntry X β J K g f z a.1 * doubleEntry X β J K g f t a.2 := by
    rw [Fintype.sum_prod_type (fun a : DoubleHistory X M × DoubleHistory X M =>
      doubleEntry X β J K g f z a.1 * doubleEntry X β J K g f t a.2),
      doubleSum,doubleSum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [he,he]
  refine Fintype.sum_equiv (doubleExchange X x M) _ _ ?_
  exact fun a => double_entry_pair X β J K g f x y a.1 a.2 hG ha

end
end PolymerGas.Point
