import PolymerGas.Gas.Contact

namespace PolymerGas.Cubical

open PolymerGas.Gas

/-- A map that preserves occupied contact steps sends reachable pairs to reachable pairs. -/
theorem reach_map {I J R S : Type} [Zero R] [Zero S]
    {G : Contact I} {H : Contact J} {x : I → R} {y : J → S}
    (f : I → J) (hf : ∀ i j, G.step x i j → H.step y (f i) (f j))
    {a b : I} (h : G.Reach x a b) : H.Reach y (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (hf _ _ e)

/-- Surjectivity on occupied sites lets a step preserving map transfer connectedness. -/
theorem connected_retract {I J R S : Type} [Zero R] [Zero S]
    {G : Contact I} {H : Contact J} {x : I → R} {y : J → S}
    (f : I → J) (hf : ∀ i j, G.step x i j → H.step y (f i) (f j))
    (hs : ∀ j, y j ≠ 0 → ∃ i, x i ≠ 0 ∧ f i = j)
    (hc : G.Connected x) : H.Connected y := by
  intro j k hj hk
  obtain ⟨i, hi, rfl⟩ := hs j hj
  obtain ⟨l, hl, rfl⟩ := hs k hk
  exact reach_map f hf (hc i l hi hl)

end PolymerGas.Cubical