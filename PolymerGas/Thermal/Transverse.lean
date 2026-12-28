import PolymerGas.Cubical.Coordinates
import PolymerGas.Activity.Span

namespace PolymerGas.Thermal
open Cubical Activity

theorem transverse_choice {D k : ℕ} (hk : k+1 < D) :
    ∃ S : Directions D ((k:ℤ)+1), ∃ j : Fin D, j ∉ S.val := by
  let e : Fin (k+1) ↪ Fin D := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa using hv⟩
  let Sval := Finset.univ.map e
  have hcard : Sval.card = k+1 := by
    simp [Sval]
  let S : Directions D ((k:ℤ)+1) := ⟨Sval, by rw [hcard]; simp⟩
  refine ⟨S, ⟨k+1,hk⟩, ?_⟩
  intro hj
  rcases Finset.mem_map.mp (show (⟨k+1,hk⟩ : Fin D) ∈ Sval from by simpa [S] using hj) with
    ⟨i, _, he⟩
  have hv := congrArg Fin.val he
  simp [e] at hv
  omega

theorem transverse_gap {L : ℕ} [NeZero L] (hl : 7 ≤ L) :
    ¬ Span 2 (0 : ZMod L) 4 := by
  rintro ⟨n, hnlo, hnhi, heq⟩
  have hz : ((4 : ℤ) - n : ZMod L) = 0 := by
    change ((4 : ℤ) : ZMod L) - (n : ZMod L) = 0
    rw [sub_eq_zero]
    simpa using heq
  have hdvd : (L : ℤ) ∣ 4 - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [← Int.cast_sub] using hz
  have hne : 4 - n ≠ 0 := by omega
  have habs : Int.natAbs (4 - n) ≤ 6 := by
    have : -2 ≤ 4 - n ∧ 4 - n ≤ 6 := by omega
    omega
  have hL : (L : ℤ) ≤ Int.natAbs (4 - n) := by
    apply Int.le_of_dvd
    · exact_mod_cast (Int.natAbs_pos.mpr hne)
    · exact Int.dvd_natAbs.mpr hdvd
  omega

end PolymerGas.Thermal
