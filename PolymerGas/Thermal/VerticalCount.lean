import PolymerGas.Cubical.Omitted

namespace PolymerGas.Thermal
open PolymerGas.Cubical
open scoped Classical

variable {d L m : ℕ} [NeZero L] [NeZero m] {p : ℤ} {R : Type} [Zero R]

theorem vertical_count (x : Site d L p m → R) (hp : 0 < p+1) :
    ((sites x).filter (fun i => ¬ horizontal i)).card ≤
      2 * (p+1).toNat * retainedSize x := by
  let V := (sites x).filter fun i => ¬ horizontal i
  let T := (sites (retained x)).filter fun i => ¬ horizontal i
  let O := omittedSites x
  have hsub : V ⊆ T ∪ O := by
    intro i hi
    have hix := Finset.mem_filter.mp hi
    have hx : x i ≠ 0 := (mem_sites i).mp hix.1
    by_cases hr : retained x i ≠ 0
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_filter.mpr
        ⟨(mem_sites i).mpr hr, hix.2⟩
    · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_filter.mpr
        ⟨(mem_sites i).mpr hx, by simpa [O] using hr⟩
  have hcard : V.card ≤ T.card + O.card := by
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ht : T.card = retainedVertical x := rfl
  have ho : O.card ≤ 2 * (p+1).toNat * (retainedSize x - retainedVertical x) := by
    simpa [O] using omitted_bound x
  have hn : retainedVertical x ≤ retainedSize x := by
    exact Finset.card_filter_le _ _
  have hpn : 0 < (p+1).toNat := by omega
  have hc : 1 ≤ 2 * (p+1).toNat := by omega
  rw [ht] at hcard
  change V.card ≤ 2 * (p+1).toNat * retainedSize x
  calc
    V.card ≤ retainedVertical x + 2 * (p+1).toNat * (retainedSize x - retainedVertical x) :=
      hcard.trans (Nat.add_le_add_left ho _)
    _ ≤ 2 * (p+1).toNat * retainedSize x := by
      have hm : retainedVertical x ≤ 2 * (p+1).toNat * retainedVertical x :=
        by simpa using Nat.mul_le_mul_right (retainedVertical x) hc
      calc
        retainedVertical x + 2 * (p+1).toNat * (retainedSize x - retainedVertical x)
            ≤ 2 * (p+1).toNat * retainedVertical x +
                2 * (p+1).toNat * (retainedSize x - retainedVertical x) :=
          Nat.add_le_add_right hm _
        _ = 2 * (p+1).toNat * retainedSize x := by
          rw [← Nat.mul_add]
          congr 1
          omega

end PolymerGas.Thermal
