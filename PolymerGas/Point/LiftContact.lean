import PolymerGas.Point.LiftCells

/-! Lift the common token first and then the second site. Either may cross the periodic seam. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ}

theorem lift_token {i : TorusSite D 0} {t : Token D L}
    (h : covers t (reduceSite L i)) :
    ∃ u, covers u i ∧ reduceToken L u = t := by
  rcases t with (a | b | c) | w <;> rcases i with x | y | z <;>
    simp only [covers, reduceSite] at h
  · exact ⟨.inl (.inl x),rfl,congrArg (fun l => Sum.inl (Sum.inl l)) h.symm⟩
  · obtain ⟨u,hu,rfl⟩ := lower_cell h
    exact ⟨.inl (.inl u),hu,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := upper_cell h
    exact ⟨.inl (.inr (.inl u)),hu,rfl⟩
  · subst b
    exact ⟨.inl (.inr (.inl y)),rfl,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := upper_cell h
    exact ⟨.inl (.inr (.inr u)),hu,rfl⟩
  · subst c
    exact ⟨.inl (.inr (.inr z)),rfl,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := dual_lower h
    exact ⟨.inr u,hu,rfl⟩

theorem lift_covered {t : Token D 0} {i : TorusSite D L}
    (h : covers (reduceToken L t) i) :
    ∃ j, covers t j ∧ reduceSite L j = i := by
  rcases t with (a | b | c) | w <;> rcases i with x | y | z <;>
    simp only [reduceToken, covers, reduceSite] at h
  · subst x
    exact ⟨.inl a,rfl,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := upper_cell h
    exact ⟨.inr (.inl u),hu,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := lower_cell h
    exact ⟨.inl u,hu,rfl⟩
  · subst y
    exact ⟨.inr (.inl b),rfl,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := lower_cell h
    exact ⟨.inr (.inl u),hu,rfl⟩
  · subst z
    exact ⟨.inr (.inr c),rfl,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := dual_upper h
    exact ⟨.inr (.inr u),hu,rfl⟩

theorem lift_neighbor {i : TorusSite D 0} {j : TorusSite D L}
    (h : (spatialGraph D L).meet (reduceSite L i) j) (hne : j ≠ reduceSite L i) :
    ∃ z, ((spatialGraph D 0).meet i z ∧ z ≠ i) ∧ reduceSite L z = j := by
  obtain ⟨t,hi,hj⟩ := h
  obtain ⟨u,hu,rfl⟩ := lift_token hi
  obtain ⟨z,hz,rfl⟩ := lift_covered hj
  exact ⟨z,⟨⟨u,hu,hz⟩,fun e => hne (congrArg _ e)⟩,rfl⟩

end
end PolymerGas.Point
