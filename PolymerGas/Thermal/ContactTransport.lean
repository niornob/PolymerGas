import PolymerGas.Cubical.ReachMap

namespace PolymerGas.Thermal

open PolymerGas.Cubical PolymerGas.Gas
open scoped Classical
noncomputable section

/-- A bijection between occupied sites that preserves contact transports
connectedness in both directions. -/
theorem connected_transport {I J R S : Type} [Zero R] [Zero S]
    {G : Contact I} {H : Contact J} {x : I → R} {y : J → S}
    (f : I → J) (hf : ∀ i, x i ≠ 0 → y (f i) ≠ 0)
    (hs : ∀ j, y j ≠ 0 → ∃ i, x i ≠ 0 ∧ f i = j)
    (hi : ∀ i j, x i ≠ 0 → x j ≠ 0 → f i = f j → i = j)
    (he : ∀ i j, x i ≠ 0 → x j ≠ 0 → (G.meet i j ↔ H.meet (f i) (f j))) :
    G.Connected x ↔ H.Connected y := by
  constructor
  · intro hc
    apply connected_retract f
      (fun i j e => ⟨hf i e.1, hf j e.2.1, (he i j e.1 e.2.1).mp e.2.2⟩)
      hs hc
  · intro hc
    by_cases hsupport : ∃ i, x i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hsupport
      let s : J → I := fun j => if hj : y j ≠ 0 then (hs j hj).choose else i₀
      have s_occ (j : J) (hj : y j ≠ 0) : x (s j) ≠ 0 := by
        simp only [s, dif_pos hj]
        exact (hs j hj).choose_spec.1
      have s_map (j : J) (hj : y j ≠ 0) : f (s j) = j := by
        simp only [s, dif_pos hj]
        exact (hs j hj).choose_spec.2
      refine connected_retract s
        (fun j k e => by
          have hj : y j ≠ 0 := e.1
          have hk : y k ≠ 0 := e.2.1
          refine ⟨s_occ j hj, s_occ k hk, ?_⟩
          exact (he (s j) (s k) (s_occ j hj) (s_occ k hk)).mpr
            (by simpa only [s_map j hj, s_map k hk] using e.2.2)) ?_ hc
      intro i hi'
      refine ⟨f i, hf i hi', ?_⟩
      exact (hi i (s (f i)) hi' (s_occ (f i) (hf i hi'))
        (s_map (f i) (hf i hi')).symm).symm
    · intro i j hi hj
      exact False.elim (hsupport ⟨i, hi⟩)

end
end PolymerGas.Thermal
