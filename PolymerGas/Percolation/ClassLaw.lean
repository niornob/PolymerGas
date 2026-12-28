import PolymerGas.Percolation.Orbit
import PolymerGas.Percolation.ClassEvents

/-! A frequently represented nonzero class generates a spanning family
of equally frequent classes. Extract the basis before sampling the plaquettes. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section
variable {N d L : ℕ} [Fact N.Prime] [NeZero L] (p : ℕ) (u : ℝ)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "q" => ((p : ℤ)+1)
local notation "D" => Directions d (q+1)
local notation "V" => (D → R)
local notation "μ" => oddsLaw u (T) p

theorem coord_zero (y : OpenSet (T) p) : coordImage p N d L y = ⊥ ↔ image (T) p y = ⊥ := by
  exact Submodule.map_eq_bot_iff (e := coordinateEquiv N d L q)

theorem coord_full (y : OpenSet (T) p) : coordImage p N d L y = ⊤ ↔ image (T) p y = ⊤ := by
  exact Submodule.map_eq_top_iff (e := coordinateEquiv N d L q)

omit [Fact N.Prime] in
theorem coord_mono : Monotone (coordImage p N d L) :=
  fun _ _ h => Submodule.map_mono (image_mono (T) p h)

def classProb (L : ℕ) [NeZero L] (v : V) :=
  event (oddsLaw u (torus R d L) p) (fun y => v ∈ coordImage p N d L y)

theorem class_move (g : SignedCells (T)) (A : V →ₗ[R] V)
    (h : ∀ z, readCycle p (g.moveCycle q z) = A (readCycle p z)) (v : V) :
    classProb p u L v ≤ classProb p u L (A v) := by
  unfold classProb event
  rw [← Equiv.sum_comp (g.act p) (fun y => if A v ∈ coordImage p N d L y then (μ) y else 0)]
  apply Finset.sum_le_sum
  intro y _
  by_cases hv : v ∈ coordImage p N d L y
  · rw [if_pos hv, if_pos, g.law_act]
    obtain ⟨z,hz,rfl⟩ := (coord_mem p y v).mp hv
    rw [← h]
    exact move_supported p g y z hz
  · rw [if_neg hv]
    split
    · exact (oddsLaw_pos _ _ _ _).le
    · exact le_rfl

theorem class_basis_bound (ho : Odd N) {c : ℝ} (hc : 0 ≤ c)
    {v : V} (hv : v ≠ 0) (h : c ≤ classProb p u L v) :
    c ^ Fintype.card D ≤ event (μ) (fun y => image (T) p y = ⊤) := by
  let A : Set V := {w | c ≤ classProb p u L w}
  have hs : Submodule.span R A = ⊤ := by
    apply orbit_span ho _ _ (show v ∈ A from h) hv
    · intro j w hw
      exact le_trans hw (class_move p u (reflection N d L j) (reflectVector j)
        (read_reflection p j) w)
    · intro σ w hw
      exact le_trans hw (class_move p u (axisAction N d L σ) (permVector σ)
        (read_permutation p σ) w)
  obtain ⟨s,hsub,hcard,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn R A
  rw [hs,finrank_top,Module.finrank_fintype_fun_eq_card] at hcard
  rw [hs] at hspan
  rw [← hcard]
  have he := event_intersections (T) p u (fun w : V => fun y => w ∈ coordImage p N d L y)
    (fun _ _ _ hxy hx => coord_mono p hxy hx) hc s (fun w hw => hsub hw)
  apply he.trans
  apply event_le (fun _ => (oddsLaw_pos _ _ _ _).le)
  intro y hy
  apply (coord_full p y).mp
  apply top_unique
  rw [← hspan]
  exact Submodule.span_le.mpr (fun w hw => hy w hw)

theorem class_lower_bound (ho : Odd N) (hd : 0 < Fintype.card D) :
    (event (μ) (fun y => image (T) p y ≠ ⊥) /
      ((Fintype.card V - 1 : ℕ) : ℝ)) ^ Fintype.card D ≤
      event (μ) (fun y => image (T) p y = ⊤) := by
  let s := (Finset.univ : Finset V).erase 0
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hd
    refine ⟨fun _ => 1,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    intro h
    exact one_ne_zero (congrFun h i)
  have hw : ∀ y, 0 ≤ (μ) y := fun y => (oddsLaw_pos _ _ _ y).le
  have he (y : OpenSet (T) p) (hy : image (T) p y ≠ ⊥) : ∃ v ∈ s, v ∈ coordImage p N d L y := by
    by_contra! h
    apply hy
    apply (coord_zero p y).mp
    apply le_bot_iff.mp
    intro v hv
    exact (show v = 0 from by
      by_contra hn
      exact h v (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩) hv)
  obtain ⟨v,hv,h⟩ := event_witness hw _ (fun v y => v ∈ coordImage p N d L y) s he hs
  rw [show s.card = Fintype.card V - 1 by simp [s]] at h
  exact class_basis_bound p u ho
    (div_nonneg (event_nonneg hw _) (Nat.cast_nonneg _)) (Finset.mem_erase.mp hv).1 h

end
end PolymerGas.Gauge
