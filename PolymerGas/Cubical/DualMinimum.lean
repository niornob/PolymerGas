import PolymerGas.Cubical.ProductSigns

/-! The two oriented grids have the same possible support sizes for
nontrivial classes. In particular both square-code species attain min(M,L). -/
namespace PolymerGas.Cubical
noncomputable section

variable {N d L M : ℕ} [NeZero L] [NeZero M] (p : ℤ)

def windingSizes (A : Cellular (ZMod N)) (M : ℕ) [NeZero M] (p : ℤ) : Set ℕ :=
  {n | ∃ z : ((Spacetime.product A M).presentation p).Cycle,
    ((Spacetime.product A M).presentation p).proj z ≠ 0 ∧ mass z.val = n}

theorem mem_windingSizes (A : Cellular (ZMod N)) (n : ℕ) :
    n ∈ windingSizes A M p ↔ ∃ z : Spacetime.Col A (p+1) M,
      (Spacetime.product A M).boundary p z = 0 ∧
      (¬ ∃ y, (Spacetime.product A M).boundary (p+1) y = z) ∧ mass z = n := by
  constructor
  · rintro ⟨z,hz,hm⟩
    refine ⟨z.val,z.property,?_,hm⟩
    rintro ⟨y,hy⟩
    exact hz ((((Spacetime.product A M).presentation p).proj_zero_iff z).mpr ⟨y,Subtype.ext hy⟩)
  · rintro ⟨z,hz,hb,hm⟩
    refine ⟨⟨z,hz⟩,?_,hm⟩
    intro he
    obtain ⟨y,hy⟩ := (((Spacetime.product A M).presentation p).proj_zero_iff _).mp he
    exact hb ⟨y,congrArg Subtype.val hy⟩

theorem same_winding_sizes (N d L M : ℕ) [NeZero L] [NeZero M] (p : ℤ) :
    windingSizes (dualGrid (ZMod N) d L) M p = windingSizes (torus (ZMod N) d L) M p := by
  ext n
  rw [mem_windingSizes,mem_windingSizes]
  apply (timeSigns N d L M (p+1)).toEquiv.exists_congr
  intro z
  change _ ↔ (Spacetime.product (torus (ZMod N) d L) M).boundary p
      (timeSigns N d L M (p+1) z) = 0 ∧
    (¬ ∃ y, (Spacetime.product (torus (ZMod N) d L) M).boundary (p+1) y =
      timeSigns N d L M (p+1) z) ∧ mass (timeSigns N d L M (p+1) z) = n
  rw [timeSigns_boundary,timeSigns_mass]
  refine and_congr (timeSigns N d L M p).map_eq_zero_iff.symm
    (and_congr (not_congr ?_) Iff.rfl)
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,timeSigns_boundary (p+1) y⟩
  · rintro ⟨w,hw⟩
    obtain ⟨y,rfl⟩ := (timeSigns N d L M (p+1+1)).surjective w
    rw [timeSigns_boundary] at hw
    exact ⟨y,(timeSigns N d L M (p+1)).injective hw⟩

theorem dual_shortest_loop (N L M : ℕ) [NeZero N] [Nontrivial (ZMod N)] [NeZero L] [NeZero M] :
    IsLeast (windingSizes (dualGrid (ZMod N) 2 L) M (-1)) (min M L) := by
  rw [same_winding_sizes]
  exact shortest_loop N L M

end
end PolymerGas.Cubical
