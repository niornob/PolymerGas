import PolymerGas.Cubical.BoxFilling
import PolymerGas.Cubical.NoVertices

/-! The residual constant in degree zero gives the total-charge criterion. -/
namespace PolymerGas.Cubical
open Matrix
noncomputable section

variable {d L : ℕ} [NeZero L] {R : Type} [CommRing R]

theorem constant_closed (k : R) :
    (torus R d L).d 0 (fun _ => k) = 0 := by
  funext c
  exact (torus_d R 0 (fun _ => k) c).trans (by simp [diff])

theorem box_constant (B : Box d L) (w : Cell d L 0 → R)
    (hw : ∀ c, InBox B 1 c → (torus R d L).d 0 w c = 0) :
    ∃ k : R, ∀ b, InBox B 0 b → w b = k := by
  obtain ⟨g,k,hg⟩ := box_contraction B (extend w) (extend_closed_on B w hw)
  refine ⟨k, ?_⟩
  intro b hb
  have he := hg b.val hb
  have hcard : b.val.2.card = 0 := by have := b.property; omega
  rw [extend_cell, if_pos hcard] at he
  have hd : diff g b.val = 0 := by
    change diff g (b.val.1, b.val.2) = 0
    rw [Finset.card_eq_zero.mp hcard, vertex_diff]
  rwa [hd, zero_add] at he

theorem box_vertices {N : ℕ} [NeZero N] (B : Box d L)
    (z : Cell d L 0 → ZMod N) (hs : Supported (InBox B 0) z) :
    (∃ y : Cell d L 1 → ZMod N, Supported (InBox B 1) y ∧
      (torus (ZMod N) d L).boundary 0 y = z) ↔ ∑ b, z b = 0 := by
  constructor
  · rintro ⟨y,_,rfl⟩
    have h := (torus (ZMod N) d L).stokes 0 (fun _ => 1) y
    rw [constant_closed, zero_dotProduct] at h
    simpa [dotProduct] using h.symm
  · intro h
    apply fill_of_orthogonal (X := torus (ZMod N) d L) (p := 0) (InBox B 1) z
    intro w hw
    obtain ⟨k,hk⟩ := box_constant B w hw
    refine Eq.trans ?_ (show k * ∑ b, z b = 0 by rw [h, mul_zero])
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : z b = 0
    · simp [hb]
    · rw [hk b (hs b hb)]

end
end PolymerGas.Cubical
