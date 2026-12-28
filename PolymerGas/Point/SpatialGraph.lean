import PolymerGas.Point.Sites
import PolymerGas.Cubical.Closure

/-! A common edge joins its endpoints, a common vertex or face joins edges, and dual closure joins faces. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ}

abbrev TorusSite (D L : ℕ) := Cell D L 0 ⊕ Cell D L ((0:ℤ)+1) ⊕ Cell D L ((0:ℤ)+1+1)

def covers : TorusSite D L ⊕ Cube D L → TorusSite D L → Prop
  | .inl (.inl a), .inl z => a = z
  | .inl (.inl a), .inr (.inl b) => IsFace a.val b.val
  | .inl (.inr (.inl b)), .inl a => IsFace a.val b.val
  | .inl (.inr (.inl b)), .inr (.inl z) => b = z
  | .inl (.inr (.inr c)), .inr (.inl b) => IsFace b.val c.val
  | .inl (.inr (.inr c)), .inr (.inr z) => c = z
  | .inr w, .inr (.inr c) => IsFace w (partner c.val)
  | _, _ => False

def spatialGraph (D L : ℕ) : Contact (TorusSite D L) :=
  Contact.ofClosures (fun i => {t | covers t i}) (by
    intro i
    refine ⟨.inl i, ?_⟩
    rcases i with a | b | c <;> exact rfl)

theorem covered_clique (S : TorusSite D L → Prop) (t : TorusSite D L ⊕ Cube D L)
    (h : ∀ i, S i → covers t i) : CliqueOn (spatialGraph D L) S :=
  fun i j hi hj => ⟨t,h i hi,h j hj⟩

theorem spatial_local (N D L : ℕ) [NeZero L] :
    LocalGraph (torus (ZMod N) D L) (spatialGraph D L) := by
  constructor
  · intro b
    apply covered_clique _ (.inl (.inr (.inl b)))
    rintro (a | e | c) h
    · exact entry_face (R := ZMod N) h
    · exact h
    · exact False.elim h
  · intro a
    apply covered_clique _ (.inl (.inl a))
    rintro (z | b | c) h
    · exact False.elim h
    · exact entry_face (R := ZMod N) h
    · exact False.elim h
  · intro d
    apply covered_clique _ (.inr (partner d.val))
    rintro (a | b | c) h
    · exact False.elim h
    · exact False.elim h
    · change entry (ZMod N) c.val d.val ≠ 0 at h
      rw [← dual_incidence] at h
      apply entry_face (R := ZMod N)
      intro he
      exact h (by rw [dualEntry,he,mul_zero])
  · intro c
    apply covered_clique _ (.inl (.inr (.inr c)))
    rintro (a | b | z) h
    · exact False.elim h
    · exact entry_face (R := ZMod N) h
    · exact h

end
end PolymerGas.Point
