import PolymerGas.Point.LayerMaximum
import PolymerGas.Point.MovingRoots
import PolymerGas.Point.NearbyCount

/-! The polynomial location weight pays for the union of possible roots at each size. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L]

def locationFactor (D : ℕ) (n : ℕ) : ℝ := (1+(n:ℝ))^D
def rootCapacity (D : ℕ) : ℝ := 17^D * sitesPerCell D

theorem near_capacity (n : ℕ) (s : Finset (TorusSite D L)) :
    ((s.biUnion (nearSites n)).card : ℝ) ≤
      (s.card * rootCapacity D) * locationFactor D n := by
  refine (Nat.cast_le.mpr (near_union_card n s)).trans_eq ?_
  unfold rootCapacity locationFactor
  push_cast
  rw [mul_pow]
  ring

theorem nearby_mass {P : TorusField N D L → Prop} {w : TorusField N D L → ℝ} {K : ℝ}
    (h : RootEstimate P (fun x => w x * locationFactor D (extent x)) K)
    (s : Finset (TorusSite D L)) (S : Finset (TorusField N D L))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hp : ∀ x ∈ S, P x)
    (hr : ∀ x ∈ S, ∃ i ∈ s, ∃ j, AtRoot j x ∧ InReach (extent x) i j) :
    (∑ x ∈ S, w x) ≤ s.card * rootCapacity D * K := by
  letI : Nonempty (TorusSite D L) := ⟨.inl (origin D L)⟩
  refine layer_maximum S w extent AtRoot (fun n => s.biUnion (nearSites n))
    (locationFactor D) (by unfold rootCapacity; positivity) hw ?_ (fun n => near_capacity n s) ?_
  · intro x hx
    obtain ⟨i,hi,j,hj,hij⟩ := hr x hx
    exact ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩,hj⟩
  · intro R
    exact h R _ (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hp x (Finset.mem_filter.mp hx).1)

end
end PolymerGas.Point
