import PolymerGas.Gauge.Representatives

/-! Fix an exhaustive order before observing the open set. Use its first
element if no pair meets both slab conditions. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section

structure Listing (I : Type) where
  head : I
  rest : List I
  complete : ∀ i, i ∈ head :: rest

variable {I : Type}

def firstOr (P : I → Prop) (fallback : I) : List I → I
  | [] => fallback
  | i :: l => if P i then i else firstOr P fallback l

def pick (o : Listing I) (P : I → Prop) := firstOr P o.head (o.head :: o.rest)

theorem pick_success (o : Listing I) (P : I → Prop) (h : ∃ i, P i) : P (pick o P) := by
  obtain ⟨i,hi⟩ := h
  have he (l : List I) (hl : i ∈ l) : P (firstOr P o.head l) := by
    induction l with
    | nil => simp at hl
    | cons j l ih =>
      rw [firstOr]
      split
      · assumption
      · next hj => exact ih ((List.mem_cons.mp hl).resolve_left (by rintro rfl; contradiction))
  exact he _ (o.complete i)

theorem pick_failure (o : Listing I) (P : I → Prop) (h : ¬ ∃ i, P i) : pick o P = o.head := by
  have he (l : List I) : firstOr P o.head l = o.head := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [firstOr,if_neg (fun hj => h ⟨j,hj⟩),ih]
  exact he _

theorem listing_exists [Finite I] (i : I) : Nonempty (Listing I) := by
  letI : Fintype I := Fintype.ofFinite I
  exact ⟨⟨i,(Finset.univ.erase i).toList,fun j => by
    by_cases h : j = i <;> simp [h]⟩⟩

variable {N d L : ℕ} [NeZero L] (p : ℕ) (m : ZMod L)
    (α : ((torus (ZMod N) d L).presentation p).H)
    (o : Listing (PairOf p α)) (y : OpenSet (torus (ZMod N) (d+1) L) p)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

def chosen := pick o (admissible p m α y)
def selectedDiff := difference m p α (chosen p m α o y)

theorem selected_iff : fills (A) p (selectedDiff p m α o y) y ↔
    slabEvent p m α y ∨ fills (A) p (difference m p α o.head) y := by
  by_cases h : slabEvent p m α y
  · exact iff_of_true (slab_fills m p α y _ (pick_success o _ h)) (.inl h)
  · rw [selectedDiff,chosen,pick_failure o _ h,or_iff_right h]

variable [NeZero N]
theorem pair_listing : Nonempty (Listing (PairOf p α)) := by
  obtain ⟨z,hz⟩ := ((T).presentation p).proj_surj α
  letI : Finite ((T).presentation p).Cycle := by
    change Finite ↥(LinearMap.ker ((T).boundary p))
    infer_instance
  exact listing_exists (I := PairOf p α) (⟨z,hz⟩,⟨z,hz⟩)

theorem single_loop_zero (ha : α ≠ 0) :
    conditionalMean (A) p y
      (embedSlice p (0 : ZMod L) (chosen p m α o y).1.val.val) = 0 ∧
    conditionalMean (A) p y
      (embedSlice p m (chosen p m α o y).2.val.val) = 0 :=
  ⟨conditional_zero _ _ _ _ (representative_winds _ _ _ ha _).2,
    conditional_zero _ _ _ _ (representative_winds _ _ _ ha _).2⟩

variable (t : ℝ)
def slabProb := event (openLaw t (A) p) (slabEvent p m α)
def selectedProb := event (openLaw t (A) p) (fun u => fills (A) p (selectedDiff p m α o u) u)
def fallbackProb := event (openLaw t (A) p) (fills (A) p (difference m p α o.head))

theorem selected_mean :
    (∑ φ, ∑ u, (jointLaw t (A) p φ u : ℂ) *
      (phase (A) p φ (embedSlice p (0 : ZMod L) (chosen p m α o u).1.val.val) *
       phase (A) p φ (-embedSlice p m (chosen p m α o u).2.val.val))) =
      (selectedProb p m α o t : ℂ) := by
  simp_rw [phase_pair]
  exact adaptive_mean t (A) p (selectedDiff p m α o)

theorem selected_bounds (ht : 0 ≤ t) :
    slabProb p m α t ≤ selectedProb p m α o t ∧
    selectedProb p m α o t ≤ slabProb p m α t + fallbackProb p m α o t ∧
    selectedProb p m α o t ≤ 1 := by
  have hw := open_nonneg t (A) p ht
  refine ⟨event_le hw (fun u h => (selected_iff p m α o u).mpr (.inl h)), ?_,
    event_le_one hw (open_total _ _ _) _⟩
  rw [selectedProb,slabProb,fallbackProb,event,event,event,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  by_cases h : slabEvent p m α u <;>
    by_cases k : fills (A) p (difference m p α o.head) u <;>
      simp [selected_iff,h,k,hw u]

end
end PolymerGas.Gauge
