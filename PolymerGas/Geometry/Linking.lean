import PolymerGas.Geometry.Homology

/-! Appendix B.3. A and B present the dual and primal homology groups.
The only compatibility used in the abstract argument is intersection Stokes,
which is proved for the cellular instance below. -/

namespace PolymerGas

noncomputable section
variable {R : Type} [CommRing R]

structure Intersections (A B : Presentation R) where
  I : A.Cycle →ₗ[R] B.Fill →ₗ[R] R
  J : A.Fill →ₗ[R] B.Cycle →ₗ[R] R
  stokes : ∀ t s, I (A.bd t) s = J t (B.bd s)

namespace Intersections

variable {A B : Presentation R} (P : Intersections A B)

/-- Canonical value on two boundaries, using an arbitrary primal preimage. -/
def canonical (a : A.B) (b : B.B) : R := P.I a.val (Classical.choose b.property)

/-- B.3(ii), without linear sections or any assumptions on the modulus. -/
theorem boundary_linking (a : A.B) (b : B.B) (t : A.Fill) (s : B.Fill)
    (ht : A.bd t = a.val) (hs : B.bd s = b.val) :
    P.canonical a b = P.I a.val s ∧ P.I a.val s = P.J t b.val := by
  have hc : B.bd (Classical.choose b.property) = b.val := Classical.choose_spec b.property
  unfold canonical
  rw [← ht, P.stokes, P.stokes, hc, hs]
  exact ⟨rfl, rfl⟩

theorem canonical_left (a : A.B) (b : B.B) (t : A.Fill) (ht : A.bd t = a.val) :
    P.canonical a b = P.J t b.val := by
  unfold canonical
  rw [← ht, P.stokes]
  exact congrArg (P.J t) (Classical.choose_spec b.property)

/-- In the composite case a filling can be chosen separately for each argument.
Stokes gives linearity in the other argument. -/
def canonicalBilin : A.B →ₗ[R] B.B →ₗ[R] R :=
  LinearMap.mk₂ R P.canonical
    (fun a a' b => by
      change P.I (a.val + a'.val) _ = _
      rw [map_add, LinearMap.add_apply]
      rfl)
    (fun r a b => by
      change P.I (r • a.val) _ = _
      rw [map_smul, LinearMap.smul_apply]
      rfl)
    (fun a b b' => by
      obtain ⟨t, ht⟩ := a.property
      rw [P.canonical_left a _ t ht, P.canonical_left a b t ht, P.canonical_left a b' t ht,
        Submodule.coe_add, map_add])
    (fun r a b => by
      obtain ⟨t, ht⟩ := a.property
      rw [P.canonical_left a _ t ht, P.canonical_left a b t ht, Submodule.coe_smul_of_tower,
        map_smul])

variable (k : A.Filling) (l : B.Filling)
  (u : A.Section) (v : B.Section) (H : A.H →ₗ[R] B.H →ₗ[R] R)

/-- Equation generalized-linking, bundled as a bilinear map. -/
def extended : A.Cycle →ₗ[R] B.Cycle →ₗ[R] R :=
  P.I.compl₂ (l.lift.comp v.exactPart) +
  P.J.compl₁₂ (k.lift.comp u.exactPart) v.hom +
  H.compl₁₂ A.proj B.proj

theorem extended_apply (a : A.Cycle) (b : B.Cycle) :
    P.extended k l u v H a b =
      P.I a (l.lift (v.exactPart b)) + P.J (k.lift (u.exactPart a)) (v.hom b) +
        H (A.proj a) (B.proj b) := rfl

theorem primal_exact (a : A.Cycle) (b : B.B) :
    P.extended k l u v H a b.val = P.I a (l.lift b) := by
  rw [P.extended_apply, v.exact_boundary, v.hom_boundary,
    (B.proj_zero_iff _).mpr b.property, map_zero, map_zero, add_zero, add_zero]

theorem dual_exact (a : A.B) (b : B.Cycle) :
    P.extended k l u v H a.val b = P.J (k.lift a) b := by
  rw [P.extended_apply, u.exact_boundary, (A.proj_zero_iff _).mpr a.property,
    map_zero, LinearMap.zero_apply, add_zero]
  have h := P.stokes (k.lift a) (l.lift (v.exactPart b))
  rw [k.right, l.right, v.exact_val] at h
  rw [h, ← map_add, sub_add_cancel]

theorem extended_canonical (a : A.B) (b : B.B) :
    P.extended k l u v H a.val b.val = P.canonical a b := by
  rw [P.primal_exact]
  exact (P.boundary_linking a b (k.lift a) (l.lift b) (k.right a) (l.right b)).1.symm

/-- B.3(i). Keep both fillings fixed while changing both representatives
and the homological correction. The difference factors through both quotients. -/
theorem choice_dependence (u' : A.Section) (v' : B.Section)
    (H' : A.H →ₗ[R] B.H →ₗ[R] R) :
    ∃ C : A.H →ₗ[R] B.H →ₗ[R] R, ∀ a b,
      P.extended k l u' v' H' a b - P.extended k l u v H a b =
        C (A.proj a) (B.proj b) := by
  let D := P.extended k l u' v' H' - P.extended k l u v H
  have left (a : A.B) (b : B.Cycle) : D a.val b = 0 := by
    simp only [D, LinearMap.sub_apply, P.dual_exact, sub_self]
  have right (a : A.Cycle) (b : B.B) : D a b.val = 0 := by
    simp only [D, LinearMap.sub_apply, P.primal_exact, sub_self]
  refine ⟨D.compl₁₂ u.rep v.rep, fun a b => ?_⟩
  have ha := left (u.exactPart a) b
  rw [u.exact_val, map_sub, LinearMap.sub_apply, sub_eq_zero] at ha
  have hb := right (u.hom a) (v.exactPart b)
  rw [v.exact_val, map_sub, sub_eq_zero] at hb
  exact ha.trans hb

end Intersections

/-- Realization for a cellulation with the adjoint pair of intersection maps. -/
def Dual.intersections {X : Cellular R} (Y : Dual X) (p : ℤ) :
    Intersections (Y.presentation p) (X.presentation p) where
  I := (dotProductBilin R R).comp
    ((Y.vartheta (p+1+1)).toLinearMap.comp (LinearMap.ker (Y.boundary (p+1+1))).subtype)
  J := (dotProductBilin R R).compl₁₂ (Y.vartheta (p+1)).toLinearMap
    (LinearMap.ker (X.boundary p)).subtype
  stokes := Y.intersection_stokes (p+1)

/-- B.3 for the paired cellulations. Part (i) is conditional on the displayed
choices, available over a field by `Presentation.choices`. The hypotheses on
these choices are inside the second conjunct so they cannot restrict (ii). -/
theorem Dual.linking {X : Cellular R} (Y : Dual X) (p : ℤ) :
    let A := Y.presentation p
    let B := X.presentation p
    let P := Y.intersections p
    (∀ (a : A.B) (b : B.B) (t : A.Fill) (s : B.Fill), A.bd t = a.val → B.bd s = b.val →
      P.canonical a b = P.I a.val s ∧ P.I a.val s = P.J t b.val) ∧
    (∀ (k : A.Filling) (l : B.Filling) (u u' : A.Section) (v v' : B.Section)
       (H H' : A.H →ₗ[R] B.H →ₗ[R] R),
      (∀ (a : A.B) (b : B.B), P.extended k l u v H a.val b.val = P.canonical a b) ∧
      ∃ C : A.H →ₗ[R] B.H →ₗ[R] R, ∀ a b,
        P.extended k l u' v' H' a b - P.extended k l u v H a b =
          C (A.proj a) (B.proj b)) := by
  intro A B P
  exact ⟨P.boundary_linking, fun k l u u' v v' H H' =>
    ⟨P.extended_canonical k l u v H, P.choice_dependence k l u v H u' v' H'⟩⟩

end
end PolymerGas
