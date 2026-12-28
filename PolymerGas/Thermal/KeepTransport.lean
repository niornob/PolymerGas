import PolymerGas.Cubical.BlockSite
import Mathlib.Data.Finset.Card

namespace PolymerGas.Thermal

open Cubical
open scoped Classical
noncomputable section

theorem retained_transport {d L m M : ℕ} [NeZero L] [NeZero M] [NeZero m]
    {p : ℤ} {R S : Type} [Zero R] [Zero S]
    {x : Site d L p M → R} {y : Site d L p m → S}
    (f : Site d L p M → Site d L p m)
    (hf : ∀ i, x i ≠ 0 → y (f i) ≠ 0)
    (hs : ∀ j, y j ≠ 0 → ∃ i, x i ≠ 0 ∧ f i = j)
    (hi : ∀ i j, x i ≠ 0 → x j ≠ 0 → f i = f j → i = j)
    (hh : ∀ i, horizontal (f i) ↔ horizontal i)
    (hc : ∀ i j, x i ≠ 0 → x j ≠ 0 → (Covers (f i) (f j) ↔ Covers i j)) :
    (sites (retained x)).card = (sites (retained y)).card := by
  have keep_iff (i) (hxi : x i ≠ 0) : Keep x i ↔ Keep y (f i) := by
    constructor
    · intro hk
      rcases hk with hhor | hnot
      · exact Or.inl ((hh i).mpr hhor)
      · right
        intro hbad
        obtain ⟨k, hyk, hkh, hcover⟩ := hbad
        obtain ⟨j, hxj, hfj⟩ := hs k hyk
        apply hnot
        refine ⟨j, hxj, (hh j).mp (by simpa [hfj] using hkh), ?_⟩
        apply (hc i j hxi hxj).mp
        simpa [hfj] using hcover
    · intro hk
      rcases hk with hhor | hnot
      · exact Or.inl ((hh i).mp hhor)
      · right
        intro hbad
        obtain ⟨j, hxj, hjh, hcover⟩ := hbad
        apply hnot
        refine ⟨f j, hf j hxj, (hh j).mpr hjh, ?_⟩
        exact (hc i j hxi hxj).mpr hcover
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi'
    rw [mem_sites, retained_ne] at hi' ⊢
    exact ⟨hf i hi'.1, (keep_iff i hi'.1).mp hi'.2⟩
  · intro i hi' j hj' heq
    exact hi i j ((retained_ne.mp ((mem_sites i).mp hi')).1)
      ((retained_ne.mp ((mem_sites j).mp hj')).1) heq
  · intro j hj
    rw [mem_sites, retained_ne] at hj
    obtain ⟨i, hxi, hfj⟩ := hs j hj.1
    refine ⟨i, ?_, hfj⟩
    rw [mem_sites, retained_ne]
    exact ⟨hxi, (keep_iff i hxi).mpr (by simpa [hfj] using hj.2)⟩

end
end PolymerGas.Thermal
