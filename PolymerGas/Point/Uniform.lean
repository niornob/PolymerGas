import PolymerGas.Point.Static

/-! The empty-edge component with a charged vertex fills the entire torus. Its only choice is the nonzero common label. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {r : TorusSite D L} {x y : TorusField N D L}

def origin (D L : ℕ) : Vtx D L := ⟨(0,∅),by simp⟩

theorem vertex_empty (hv : vertexCount x = 0) : (profileOf x).vertex = 0 := by
  funext a
  by_contra hn
  exact (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩).ne' hv

theorem constant_nonzero (hx : AtRoot r x) (he : linkCount x = 0) (hv : vertexCount x ≠ 0)
    (a : Vtx D L) : (profileOf x).vertex a ≠ 0 := by
  obtain ⟨u,hu⟩ := static_constant hx he
  intro hz
  have ha : u = 0 := (hu a).symm.trans hz
  exact hv (by simp [vertexCount,occupied,hu,ha])

theorem uniform_counts (hx : AtRoot r x) (he : linkCount x = 0) (hv : vertexCount x ≠ 0) :
    vertexCount x = L^D ∧ tileCount x = 0 := by
  constructor
  · have hh : occupied (profileOf x).vertex = Finset.univ := by
      ext a
      simp [occupied,constant_nonzero hx he hv a]
    rw [vertexCount,hh,Finset.card_univ]
    simpa [Vtx] using card_cell D L 0
  · simp [tileCount,static_no_faces hx he hv,occupied]

theorem uniform_card [NeZero N] (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, AtRoot r x) (he : ∀ x ∈ S, linkCount x = 0)
    (hv : ∀ x ∈ S, vertexCount x ≠ 0) : S.card ≤ N-1 := by
  let w := fun x : TorusField N D L => (profileOf x).vertex (origin D L)
  have hi : Set.InjOn w S := by
    intro x hx y hy hh
    refine static_unique (hS x hx) (hS y hy) (he x hx) (he y hy) ?_
      ((static_no_faces (hS x hx) (he x hx) (hv x hx)).trans
        (static_no_faces (hS y hy) (he y hy) (hv y hy)).symm)
    obtain ⟨a,ha⟩ := static_constant (hS x hx) (he x hx)
    obtain ⟨b,hb⟩ := static_constant (hS y hy) (he y hy)
    unfold w at hh
    rw [ha,hb] at hh
    funext z
    rw [ha,hb,hh]
  have hm : Set.MapsTo w S (Finset.univ.erase (0 : ZMod N)) := fun x hx =>
    Finset.mem_erase.mpr ⟨constant_nonzero (hS x hx) (he x hx) (hv x hx) _,Finset.mem_univ _⟩
  simpa [ZMod.card] using Finset.card_le_card_of_injOn w hm hi

end
end PolymerGas.Point
