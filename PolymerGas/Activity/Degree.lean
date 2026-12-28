import PolymerGas.Cubical.BlockSite
import PolymerGas.Gas.SupportBound

/-! All neighbors are determined by the block offset, the d spatial offsets
and the set of occupied directions. The degree separates the two site types. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

private def shift {L : ℕ} (a : ZMod L) (c : Fin 3) : ZMod L :=
  if c = 0 then a else if c = 1 then a+1 else a-1

private theorem code {L : ℕ} {a b : ZMod L} (h : Nearby a b) :
    ∃ c : Fin 3, shift a c = b := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem site_ext {D L m : ℕ} {p : ℤ} {i j : Site D L p m}
    (ht : block i = block j) (hs : space i = space j) : i = j := by
  rcases i with ⟨t,a⟩|⟨t,a⟩ <;> rcases j with ⟨u,b⟩|⟨u,b⟩
  · exact congrArg Sum.inl (Prod.ext ht (Subtype.ext hs))
  · have := congrArg (fun c : Cube D L => (c.2.card : ℤ)) hs
    change (a.val.2.card : ℤ) = b.val.2.card at this
    rw [a.property,b.property] at this
    omega
  · have := congrArg (fun c : Cube D L => (c.2.card : ℤ)) hs
    change (a.val.2.card : ℤ) = b.val.2.card at this
    rw [a.property,b.property] at this
    omega
  · exact congrArg Sum.inr (Prod.ext ht (Subtype.ext hs))

theorem block_degree (D L m : ℕ) [NeZero L] [NeZero m] (p : ℤ) :
    (blockContact D L p m).DegreeLE (3 * 6^D) := by
  intro i
  let V := (blockContact D L p m).Neighbor i
  have he (j : V) : ∃ c : Fin 3 × (Fin D → Fin 3) × Finset (Fin D),
      block j.val = shift (block i) c.1 ∧
      space j.val = (fun r => shift ((space i).1 r) (c.2.1 r),c.2.2) := by
    obtain ⟨ht,y,hi,hj⟩ := j.property.1
    obtain ⟨a,ha⟩ := code ht
    choose b hb using fun r => code (face_step hi hj r)
    exact ⟨(a,b,(space j.val).2),ha.symm,Prod.ext (funext fun r => (hb r).symm) rfl⟩
  choose f hf using he
  have hh : Function.Injective f := by
    intro x y heq
    have h := hf x
    rw [heq] at h
    exact Subtype.ext (site_ext (h.1.trans (hf y).1.symm) (h.2.trans (hf y).2.symm))
  refine (Fintype.card_le_of_injective f hh).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin, ← mul_pow]
  rfl

end
end PolymerGas.Activity
