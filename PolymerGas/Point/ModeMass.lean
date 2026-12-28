import PolymerGas.Duality.Weights

namespace PolymerGas.Point

open scoped Classical

theorem mode_mass {N : ℕ} [NeZero N] (σ : ZMod N ≃ ZMod N) (hσ : σ 0 = 0)
    (g : ZMod N → ℂ) :
    (∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖g (σ j)‖) =
    ∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖g j‖ := by
  apply Finset.sum_bij (fun j _ => σ j)
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ] at hj ⊢
    refine ⟨?_, trivial⟩
    intro h
    apply hj.1
    have hs0 : σ.symm 0 = 0 := by
      apply σ.injective
      simp [hσ]
    simpa [hs0] using congrArg σ.symm h
  · intro a ha b hb hab
    exact σ.injective hab
  · intro b hb
    refine ⟨σ.symm b, ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ] at hb ⊢
      refine ⟨?_, trivial⟩
      intro hz
      apply hb.1
      have := congrArg σ hz
      simpa [hσ] using this
    · simp
  · intro j hj
    rfl

end PolymerGas.Point
