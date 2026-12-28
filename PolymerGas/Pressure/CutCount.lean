import PolymerGas.Pressure.CutPoints

/-! Count the cells removed by a cut, keeping the orientation multiplicity. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L]

theorem cut_count (d L l a n : ℕ) [NeZero L] :
    (cutCells d L l a n).card =
      (L^d - (L/l * (l-2*a))^d) * d.choose n := by
  let e := splitCell d L n
  let S := (boxPoints d L l a)ᶜ
  let T := (Finset.univ.powersetCard n : Finset (Finset (Fin d)))
  have he : cutCells d L l a n =
      (S ×ˢ (Finset.univ : Finset ↥T)).map e.symm.toEmbedding := by
    ext c
    rw [mem_cutCells,Finset.mem_map]
    constructor
    · intro h
      exact ⟨e c,Finset.mem_product.mpr ⟨Finset.mem_compl.mpr h,Finset.mem_univ _⟩,
        e.symm_apply_apply _⟩
    · rintro ⟨b,hb,rfl⟩
      exact Finset.mem_compl.mp (Finset.mem_product.mp hb).1
  rw [he,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_coe]
  unfold S T
  rw [Finset.card_compl,card_boxPoints,Finset.card_powersetCard]
  simp [Vertex,ZMod.card]

end
end PolymerGas.Pressure
