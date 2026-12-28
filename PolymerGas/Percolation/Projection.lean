import PolymerGas.Percolation.Odds
import PolymerGas.Percolation.Rank

/-! The kernel of the homology map consists precisely of ambient
boundaries which vanish at every closed plaquette. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def projectBoundary : LinearMap.range (X.boundary (p+1+1)) →ₗ[ZMod N]
    (OpenCells X p (fun i => !y i) → ZMod N) where
  toFun b i := b.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inclusion_zero_iff (v : LinearMap.ker (openBoundary X p y)) :
    inclusion X p y v = 0 ↔
      extend X p y v.val ∈ LinearMap.range (X.boundary (p+1+1)) := by
  let z : LinearMap.ker (X.boundary (p+1)) :=
    ⟨extend X p y v.val, by rw [LinearMap.mem_ker, extend_boundary]; exact v.property⟩
  change (X.presentation (p+1)).proj z = 0 ↔ _
  rw [Presentation.proj_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b, Subtype.ext hb⟩

def supportedBoundary : LinearMap.ker (inclusion X p y) →ₗ[ZMod N]
    LinearMap.range (X.boundary (p+1+1)) where
  toFun v := ⟨extend X p y v.val.val, (inclusion_zero_iff X p y v.val).mp v.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem supportedBoundary_injective : Function.Injective (supportedBoundary X p y) := by
  intro x z h
  exact Subtype.ext (Subtype.ext (extend_injective X p y (congrArg Subtype.val h)))

theorem range_supportedBoundary :
    LinearMap.range (supportedBoundary X p y) = LinearMap.ker (projectBoundary X p y) := by
  ext b
  constructor
  · rintro ⟨v,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    exact extend_zero X p y v.val.val i.val (by simpa using i.property)
  · intro hb
    rw [LinearMap.mem_ker] at hb
    let v : OpenCells X p y → ZMod N := fun i => b.val i.val
    have he : extend X p y v = b.val := by
      funext i
      by_cases hi : y i = true
      · exact extend_at X p y v ⟨i,hi⟩
      · rw [extend_zero X p y v i hi]
        exact (congrFun hb ⟨i,by simpa using hi⟩).symm
    have hv : v ∈ LinearMap.ker (openBoundary X p y) := by
      rw [LinearMap.mem_ker, ← extend_boundary, he]
      obtain ⟨w,hw⟩ := b.property
      rw [← hw, X.boundary_boundary]
    have hz : (⟨v,hv⟩ : LinearMap.ker (openBoundary X p y)) ∈
        LinearMap.ker (inclusion X p y) := by
      rw [LinearMap.mem_ker, inclusion_zero_iff]
      change extend X p y v ∈ _
      rw [he]
      exact b.property
    exact ⟨⟨_,hz⟩,Subtype.ext he⟩

variable [Fact N.Prime]

theorem image_rank_balance :
    Module.finrank (ZMod N) (image X p y) + openRank X p y +
      Module.finrank (ZMod N) (LinearMap.range (X.boundary (p+1+1))) =
    openCount X p y + Module.finrank (ZMod N) (LinearMap.range (projectBoundary X p y)) := by
  have hi := (inclusion X p y).finrank_range_add_finrank_ker
  have hb := (openBoundary X p y).finrank_range_add_finrank_ker
  have hp := (projectBoundary X p y).finrank_range_add_finrank_ker
  rw [← range_supportedBoundary, LinearMap.finrank_range_of_inj
    (supportedBoundary_injective X p y)] at hp
  rw [Module.finrank_fintype_fun_eq_card] at hb
  rw [openCount_eq_card, image, openRank]
  omega

end
end PolymerGas.Gauge
