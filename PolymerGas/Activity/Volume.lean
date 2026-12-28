import PolymerGas.Activity.Degree

namespace PolymerGas.Activity
open Cubical
open scoped Classical

theorem site_volume (D L m : ℕ) [NeZero L] [NeZero m] (p : ℤ) :
    Fintype.card (Cubical.Site D L p m) ≤ 2^D * L^D * m := by
  let f : Cubical.Site D L p m → ZMod m × (Fin D → ZMod L) × Finset (Fin D) :=
    fun s => (block s, (space s).1, (space s).2)
  have hf : Function.Injective f := by
    intro i j h
    apply site_ext
    · exact congrArg Prod.fst h
    · exact Prod.ext (congrArg (fun q => q.2.1) h) (congrArg (fun q => q.2.2) h)
  calc
    Fintype.card (Cubical.Site D L p m) ≤
        Fintype.card (ZMod m × (Fin D → ZMod L) × Finset (Fin D)) :=
      Fintype.card_le_of_injective f hf
    _ = m * L^D * 2^D := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_finset, Fintype.card_fin]
      simp only [ZMod.card]
      ring
    _ = 2^D * L^D * m := by ring

end PolymerGas.Activity
