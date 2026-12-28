import PolymerGas.Point.SquareExpansion
import PolymerGas.Point.InsertPartition

/-! The partition function is the sum over unordered families of pairwise separated profiles. -/

namespace PolymerGas.Point
open Gas Cubical Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L]

def SquareSeparated (s : Finset (SquareLabel N L)) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → SquareApart a.val b.val

theorem square_separated_insert {x : SquareLabel N L} {s : Finset (SquareLabel N L)} (hx : x ∉ s) :
    SquareSeparated (insert x s) ↔ SquareSeparated s ∧ ∀ a ∈ s, SquareApart a.val x.val := by
  constructor
  · intro h
    have hs := Finset.subset_insert x s
    exact ⟨fun a ha b hb => h a (hs ha) b (hs hb),
      fun a ha => h a (hs ha) x (Finset.mem_insert_self _ _) (fun e => hx (e ▸ ha))⟩
  · rintro ⟨hs,hx⟩ a ha b hb hne
    rcases Finset.mem_insert.mp ha with ea | ha'
    · subst a
      exact square_apart_symm (hx _ ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hne)))
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · subst b
        exact hx _ ha'
      · exact hs a ha' b hb' hne

abbrev SquareFamily (N L : ℕ) [NeZero L] := {s : Finset (SquareLabel N L) // SquareSeparated s}

variable (z : SquareLabel N L → ℂ)

def squareFamilyWeight (s : Finset (SquareLabel N L)) :=
  if SquareSeparated s then ∏ x ∈ s, z x else 0

theorem square_family_insert (s : Finset (SquareLabel N L)) (x : SquareLabel N L)
    (hx : x ∉ s) : squareFamilyWeight z (insert x s) =
      squareFamilyWeight z s * z x * ∏ y ∈ s, (1 + squareKernel y x) := by
  by_cases ha : ∀ a ∈ s, SquareApart a.val x.val
  · have he : (∏ y ∈ s, (1 + squareKernel y x)) = 1 :=
      Finset.prod_eq_one (fun y hy => by simp [squareKernel,ha y hy])
    rw [he,mul_one]
    have hiff : SquareSeparated (insert x s) ↔ SquareSeparated s := by
      rw [square_separated_insert hx]
      exact ⟨And.left,fun h => ⟨h,ha⟩⟩
    simp only [squareFamilyWeight,hiff,Finset.prod_insert hx]
    split <;> simp [mul_comm]
  · have he : (∏ y ∈ s, (1 + squareKernel y x)) = 0 := by
      push Not at ha
      obtain ⟨y,hy,hn⟩ := ha
      exact Finset.prod_eq_zero hy (by simp [squareKernel,hn])
    rw [he,mul_zero]
    exact if_neg (fun h => ha ((square_separated_insert hx).mp h).2)

variable [NeZero N]

theorem square_partition :
    (∑ s : SquareFamily N L, ∏ x ∈ s.val, z x) = partition squareKernel z := by
  have he := insert_partition squareKernel z (squareFamilyWeight z) square_diagonal
    (square_family_insert z)
  have h0 : squareFamilyWeight z ∅ = 1 := by simp [squareFamilyWeight,SquareSeparated]
  rw [h0,one_mul] at he
  refine Eq.trans ?_ he
  rw [← Fintype.sum_subtype_add_sum_subtype (p := SquareSeparated) (squareFamilyWeight z)]
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (f := fun s : {s : Finset (SquareLabel N L) // ¬ SquareSeparated s} =>
      squareFamilyWeight z s.val) (fun s _ => if_neg s.property),add_zero]
  exact Finset.sum_congr rfl fun s _ => (if_pos s.property).symm

end
end PolymerGas.Point
