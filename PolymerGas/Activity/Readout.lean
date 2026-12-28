import PolymerGas.Activity.Coarse
import PolymerGas.Geometry.SliceBoundary
import PolymerGas.Cubical.FineTime

/-! Read full fine labels from a cycle. The incoming alignment attaches the
slab [i−1,i] to horizontal slice i. The outgoing alignment uses [i,i+1]. -/

namespace PolymerGas.Activity
open Spacetime Cubical
open scoped Classical
noncomputable section

variable {N M m : ℕ} [NeZero M] [NeZero m] {X : Cellular (ZMod N)} {p : ℤ}

def column (d : Bool) (x : Spacetime.Col X (p+1) M) (a : X.cell (p+1)) (i : ZMod M) :=
  vert X (p+1) x (if d then i-1 else i) a

omit [NeZero M] in
theorem read_column (d : Bool) (x : Spacetime.Col X (p+1) M) (a : X.cell (p+1)) (i : ZMod M) :
    column d x a (slabIndex d i) = x (.inr (i,a)) := by
  cases d <;> simp [column,slabIndex,vert]

theorem cycle_step (d : Bool) (x : Spacetime.Col X (p+1) M)
    (hx : (product X M).boundary p x = 0) (a : X.cell (p+1)) (i : ZMod M) :
    step d (column d x a) i =
      (-1 : ZMod N)^(p+1).natAbs * X.boundary (p+1) (hor X (p+1) x i) a := by
  rw [cycle_hor X p x hx, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_mul_neg,
    one_mul, one_pow, one_mul, Pi.sub_apply]
  cases d <;> simp [step,column]

variable (F : Finset (ZMod m × X.cell (p+1+1)))

def readSite (x : Spacetime.Col X (p+1) M) (j : ↥F) : History M N j.val.1 :=
  fun i => x (.inl (i.val,j.val.2))

def HorizontalOn (x : Spacetime.Col X (p+1) M) : Prop :=
  ∀ b c, (b,c) ∈ F ↔ ∃ i ∈ slices M b, x (.inl (i,c)) ≠ 0

def touched (face : X.cell (p+1+1) → Finset (X.cell (p+1))) (a : X.cell (p+1)) :=
  incident (fun j : ↥F => j.val.1) (fun j => face j.val.2) a

def VerticalOn (face : X.cell (p+1+1) → Finset (X.cell (p+1)))
    (R : X.cell (p+1) → Finset (ZMod m)) (d : Bool) (x : Spacetime.Col X (p+1) M) : Prop :=
  ∀ a b, b ∈ R a ↔ b ∉ touched F face a ∧ ∃ i ∈ slices M b, column d x a i ≠ 0

variable {x y : Spacetime.Col X (p+1) M}

omit [NeZero m] in
theorem read_nonzero (hx : HorizontalOn F x) (j : ↥F) : readSite F x j ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := (hx _ _).mp j.property
  exact fun h => hn (congrFun h ⟨i,hi⟩)

theorem read_eq (hM : m ≤ M) (hx : HorizontalOn F x) (hy : HorizontalOn F y)
    (he : readSite F x = readSite F y) (i : ZMod M) :
    hor X (p+1) x i = hor X (p+1) y i := by
  funext c
  let b := (TimeBlocks.balanced M m hM).owner i
  have hi := (slices_owner hM i b).mpr rfl
  by_cases h : (b,c) ∈ F
  · exact congrFun (congrFun he ⟨(b,c),h⟩) ⟨i,hi⟩
  have ho {z : Spacetime.Col X (p+1) M} (hz : HorizontalOn F z) : z (.inl (i,c)) = 0 :=
    Classical.byContradiction fun hn => h ((hz _ _).mpr ⟨i,hi,hn⟩)
  exact (ho hx).trans (ho hy).symm

theorem read_inj (hM : m ≤ M) (d : Bool) (hx : HorizontalOn F x) (hy : HorizontalOn F y)
    (he : (readSite F x, column d x) = (readSite F y, column d y)) : x = y := by
  funext u
  rcases u with ⟨i,c⟩|⟨i,a⟩
  · exact congrFun (read_eq F hM hx hy (congrArg Prod.fst he) i) c
  · rw [← read_column d x a i, ← read_column d y a i]
    exact congrFun (congrFun (congrArg Prod.snd he) a) _

theorem cycle_matches (d : Bool) (face : X.cell (p+1+1) → Finset (X.cell (p+1)))
    (hf : ∀ a c, X.bd (p+1) a c ≠ 0 → a ∈ face c)
    (R : X.cell (p+1) → Finset (ZMod m)) (hx : HorizontalOn F x)
    (hv : VerticalOn F face R d x) (hc : (product X M).boundary p x = 0)
    (a : X.cell (p+1)) : Matches d (touched F face a) (R a) (column d x a) := by
  refine ⟨fun b hb => ((hv a b).mp hb).1, ?_⟩
  intro b hb
  refine ⟨?_, by rw [hv, and_iff_right hb]⟩
  intro i hi
  rw [cycle_step d x hc, Cellular.boundary_apply]
  suffices hh : (∑ c, X.bd (p+1) a c * hor X (p+1) x i c) = 0 by rw [hh,mul_zero]
  apply Finset.sum_eq_zero
  intro c _
  by_cases he : X.bd (p+1) a c = 0
  · rw [he,zero_mul]
  have hz : hor X (p+1) x i c = 0 := by
    by_contra hn
    have hj : (b,c) ∈ F := (hx b c).mpr ⟨i,hi,hn⟩
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(b,c),hj⟩,rfl,hf a c he⟩)
  rw [hz,mul_zero]

end
end PolymerGas.Activity
