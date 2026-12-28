import PolymerGas.Duality.Alignment
import PolymerGas.Cubical.SmallFilling

/-! Block addresses on paired dual labels. Both components use the
original primal slice index, including in even spatial dimension. -/
namespace PolymerGas.Duality
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (d M : ℕ)
    (p q : ℤ) (h : p+q+1 = d)

def alignedCell : Cell X p M ≃ Cell (physical Y d) q M :=
  (Equiv.sumCongr
    (Equiv.prodCongr (Equiv.addRight (-1)) (matching Y d (p+1) q (by omega)))
    (Equiv.prodCongr (Equiv.refl _) (matching Y d p (q+1) (by omega)))).trans
      (Equiv.sumComm _ _)

variable [NeZero M]

theorem aligned_ne (z : (productDual X M).Col p) (a : Cell X p M) :
    aligned Y d M p q h z (alignedCell Y d M p q h a) ≠ 0 ↔ z a ≠ 0 := by
  rcases a with ⟨i,b⟩ | ⟨i,a⟩
  · have he := aligned_vertical Y d M p q h z i b
    rw [sub_eq_add_neg] at he
    change aligned Y d M p q h z (.inr (i + -1,matching Y d (p+1) q (by omega) b)) ≠ 0 ↔ _
    rw [he]
    split <;> simp
  · change aligned Y d M p q h z (.inl (i,matching Y d p (q+1) (by omega) a)) ≠ 0 ↔ _
    rw [aligned_horizontal]

variable {L m : ℕ} (G : Cubical.Grid (physical Y d) d L) (T : Cubical.TimeBlocks M m)

theorem aligned_block (a : Cell X p M) :
    Cubical.block (G.address T true (alignedCell Y d M p q h a)) =
      T.owner (Cubical.Grid.sliceOf a) := by
  rcases a with ⟨i,b⟩ | ⟨i,a⟩
  · change T.owner (i + -1 + 1) = T.owner i
    rw [neg_add_cancel_right]
  · rfl

def pairedContact : Gas.Contact (Cell X p M) where
  meet a b := (G.fineContact T true q).meet
    (alignedCell Y d M p q h a) (alignedCell Y d M p q h b)
  self _ := (G.fineContact T true q).self _
  symm := fun _ _ h => (G.fineContact T true q).symm h

theorem aligned_connected (z : (productDual X M).Col p)
    (hc : (pairedContact Y d M p q h G T).Connected z) :
    (G.fineContact T true q).Connected (aligned Y d M p q h z) := by
  refine Cubical.connected_retract (alignedCell Y d M p q h) ?_ ?_ hc
  · intro i j e
    exact ⟨(aligned_ne Y d M p q h z i).mpr e.1,(aligned_ne Y d M p q h z j).mpr e.2.1,e.2.2⟩
  · intro b hb
    obtain ⟨a,rfl⟩ := (alignedCell Y d M p q h).surjective b
    exact ⟨a,(aligned_ne Y d M p q h z a).mp hb,rfl⟩

theorem paired_support (z : (productDual X M).Col p) (P : Cell (physical Y d) q M → Prop) :
    Cubical.Supported P (aligned Y d M p q h z) ↔
      Cubical.Supported (P ∘ alignedCell Y d M p q h) z := by
  constructor
  · exact fun hz i hi => hz _ ((aligned_ne Y d M p q h z i).mpr hi)
  · intro hz b hb
    obtain ⟨a,rfl⟩ := (alignedCell Y d M p q h).surjective b
    exact hz a ((aligned_ne Y d M p q h z a).mp hb)

end
end PolymerGas.Duality
