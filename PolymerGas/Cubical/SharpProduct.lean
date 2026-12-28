import PolymerGas.Cubical.ProductWeight
import PolymerGas.Cubical.Translates

/-! Coordinate sheets realize the two sharp bounds separately and together. -/
namespace PolymerGas.Cubical
open Spacetime
noncomputable section

variable {N d L M : ℕ} [NeZero N] [NeZero L] [NeZero M] {p : ℤ}

omit [NeZero N] in
theorem mass_zero {A : Type} [Fintype A] : mass (0 : A → ZMod N) = 0 := by
  simp [mass]

omit [NeZero N] in
theorem mass_join (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) [NeZero M]
    (h : X.Col (p+1)) (v : X.Col p) :
    mass (joinChain X p M h v) = mass h + M * mass v := by
  rw [mass_split X]
  have he (i : ZMod M) : mass (hor X p (joinChain X p M h v) i) =
      if i = 0 then mass h else 0 := by
    rw [join_hor]
    split <;> simp [mass_zero]
  simp [he,join_vert,ZMod.card]

variable [Nontrivial (ZMod N)]

omit [NeZero N] in
theorem sheet_witness (S : Directions d (p+1)) (y : Vertex d L) :
    ∃ z : ((torus (ZMod N) d L).presentation p).Cycle,
      ((torus (ZMod N) d L).presentation p).proj z ≠ 0 ∧ mass z.val = L ^ (p+1).toNat := by
  refine ⟨⟨sheet (ZMod N) S y,sheet_cycle (ZMod N) S y⟩,generator_ne (ZMod N) S y,?_⟩
  rw [mass_card]
  exact sheet_card (ZMod N) S y

theorem product_minimum (S : Directions d (p+1+1)) (T : Directions d (p+1)) :
    IsLeast {n : ℕ | ∃ z : (torusTime N d L M p).Cycle,
      (torusTime N d L M p).proj z ≠ 0 ∧ mass z.val = n}
      (min (L ^ (p+1+1).toNat) (M * L ^ (p+1).toNat)) := by
  constructor
  · let X := torus (ZMod N) d L
    obtain ⟨a,ha,hm⟩ := sheet_witness (N := N) (p := p+1) S (0 : Vertex d L)
    obtain ⟨b,hb,hn⟩ := sheet_witness (N := N) (p := p) T (0 : Vertex d L)
    rcases le_total (L ^ (p+1+1).toNat) (M * L ^ (p+1).toNat) with h | h
    · refine ⟨joinCycle X p M a 0,?_,?_⟩
      · intro hz
        have he := winding_join X p (0 : ZMod M) a 0
        rw [hz,map_zero] at he
        exact ha (congrArg Prod.fst he.symm)
      · change mass (joinChain X (p+1) M a.val 0) = _
        rw [mass_join,mass_zero,mul_zero,add_zero,hm,min_eq_left h]
    · refine ⟨joinCycle X p M 0 b,?_,?_⟩
      · intro hz
        have he := winding_join X p (0 : ZMod M) 0 b
        rw [hz,map_zero] at he
        exact hb (congrArg Prod.snd he.symm)
      · change mass (joinChain X (p+1) M 0 b.val) = _
        rw [mass_join,mass_zero,zero_add,hn,min_eq_right h]
  · rintro _ ⟨z,hz,rfl⟩
    exact winding_mass z hz

theorem shortest_loop (N L M : ℕ) [NeZero N] [Nontrivial (ZMod N)] [NeZero L] [NeZero M] :
    IsLeast {n : ℕ | ∃ z : (torusTime N 2 L M (-1)).Cycle,
      (torusTime N 2 L M (-1)).proj z ≠ 0 ∧ mass z.val = n} (min M L) := by
  have he := product_minimum (N := N) (d := 2) (L := L) (M := M) (p := -1)
    ⟨{0},by simp⟩ ⟨∅,by simp⟩
  rw [show ((-1 : ℤ)+1+1).toNat = 1 by decide,show ((-1 : ℤ)+1).toNat = 0 by decide,
    pow_one,pow_zero,mul_one,min_comm] at he
  exact he

end
end PolymerGas.Cubical
