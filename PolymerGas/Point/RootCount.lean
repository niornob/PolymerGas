import PolymerGas.Point.Reconstruct
import PolymerGas.Point.Decisions
import PolymerGas.Point.BudgetsRoot

/-! The point-charge root count. Only the edge successes cost a binomial coefficient involving v. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] [NeZero N] {r : TorusSite D L} {z : Profile N D L}

def rootCount (N Δ v k f : ℕ) :=
  (Δ * (v+k+f) + 1).choose k * 2^(Δ * (k+f) + 1) * N^(1 + 2*k + f)

theorem profile_count_exact (hd : (spatialGraph D L).DegreeLE Δ) (s : Finset (Profile N D L))
    (hs : ∀ x ∈ s, RootProfile r v k f x) :
    s.card ≤ N * (records (ZMod N × ZMod N) (Δ * (v+k+f) + 1) k *
      records (ZMod N) (Δ * (k+f) + 1) f) := by
  let w := fun x : Profile N D L => rootValue x r
  let C := records (ZMod N × ZMod N) (Δ * (v+k+f) + 1) k *
    records (ZMod N) (Δ * (k+f) + 1) f
  rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ) (fun x _ => Finset.mem_univ (w x))]
  refine (Finset.sum_le_sum (g := fun _ => C) ?_).trans_eq ?_
  · intro a _
    have ht (x) (hx : x ∈ s.filter fun z => w z = a) := hs x (Finset.mem_filter.mp hx).1
    exact decision_count (profile_separates ht (fun _ hx _ hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      (links_within hd ht) (tiles_within hd ht)
  · simp [C,ZMod.card]

theorem point_root_count (hd : (spatialGraph D L).DegreeLE Δ) (s : Finset (Profile N D L))
    (hs : ∀ x ∈ s, RootProfile r v k f x) : s.card ≤ rootCount N Δ v k f := by
  refine (profile_count_exact hd s hs).trans ?_
  simp only [rootCount,records,Fintype.card_prod,ZMod.card]
  calc
    _ ≤ N * (((Δ * (v+k+f) + 1).choose k * (N*N)^k) * (2^(Δ * (k+f) + 1) * N^f)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))
    _ = _ := by
      rw [pow_add N,pow_add N,pow_one,pow_mul N,sq]
      ring

end
end PolymerGas.Point
