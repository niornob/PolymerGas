import PolymerGas.Point.SquareRootSum
import PolymerGas.Point.LayerMaximum

/-! A square polymer is a nonempty connected profile. The only interaction between polymers is exclusion. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L]

abbrev SquareLabel (N L : ℕ) [NeZero L] :=
  {z : Profile N 2 L // ∃ r, SquareAt r z}

def SquareApart (a x : Profile N 2 L) :=
  ∀ i ∈ footprint a, ∀ j ∈ footprint x, ¬ (squareGraph L).meet i j

theorem square_apart_symm {a x : Profile N 2 L} (h : SquareApart a x) : SquareApart x a :=
  fun i hi j hj hm => h j hj i hi ((squareGraph L).symm hm)

def squareKernel (a x : SquareLabel N L) : ℂ :=
  if SquareApart a.val x.val then 0 else -1

def labelCost (γ : ℝ) (x : SquareLabel N L) :=
  squareCost γ (centers x.val) x.val.links.card

theorem square_kernel_symm (a x : SquareLabel N L) :
    squareKernel a x = squareKernel x a := by
  have he : SquareApart a.val x.val ↔ SquareApart x.val a.val :=
    ⟨square_apart_symm,square_apart_symm⟩
  simp only [squareKernel,he]

theorem square_kernel_norm (a x : SquareLabel N L) : ‖1 + squareKernel a x‖ ≤ 1 := by
  unfold squareKernel
  split <;> simp

theorem square_diagonal (a : SquareLabel N L) : squareKernel a a = -1 := by
  obtain ⟨r,hr⟩ := a.property
  exact if_neg (fun h => h r hr.1 r hr.1 ((squareGraph L).self _))

theorem square_reroot (x : SquareLabel N L) {i : TorusSite 2 L}
    (hi : i ∈ footprint x.val) : SquareAt i x.val := by
  obtain ⟨r,hr⟩ := x.property
  refine ⟨hi,fun j hj => ?_⟩
  exact (Relation.ReflTransGen.symmetric
    (fun _ _ h => ⟨h.2.1,h.1,(squareGraph L).symm h.2.2⟩) (hr.2 i hi)).trans (hr.2 j hj)

def squareVicinity (a : Profile N 2 L) :=
  (footprint a).biUnion fun i => queries (squareGraph L) i {i}

theorem square_vicinity_card (a : Profile N 2 L) :
    (squareVicinity a).card ≤ (1 + squareDegree) * (centers a + a.links.card) := by
  rw [← square_size,Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro i _
  simpa [Nat.add_comm] using queries_card _ (square_torus_degree L) i {i}

theorem square_contact {a x : Profile N 2 L} (h : ¬ SquareApart a x) :
    ∃ j ∈ squareVicinity a, j ∈ footprint x := by
  unfold SquareApart at h
  push Not at h
  obtain ⟨i,hi,j,hj,hm⟩ := h
  refine ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,?_⟩,hj⟩
  by_cases he : j = i
  · exact Finset.mem_insert.mpr (.inl he)
  · exact query_neighbor _ (Finset.mem_singleton_self i) hm he

end
end PolymerGas.Point
