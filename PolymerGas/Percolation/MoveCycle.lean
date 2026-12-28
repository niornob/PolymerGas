import PolymerGas.Percolation.SignedCells
import PolymerGas.Cubical.Homology

/-! Signed transport of open cycles and evaluation of their periods. -/
namespace PolymerGas.Gauge
open Cubical Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} {X : Cellular (ZMod N)}

namespace SignedCells
variable (g : SignedCells X) (q : ℤ)

def move (v : X.Col q) : X.Col q :=
  fun i => g.sign q ((g.perm q).symm i) * v ((g.perm q).symm i)

theorem move_at (v : X.Col q) (i : X.cell q) :
    g.move q v (g.perm q i) = g.sign q i * v i := by simp [move]

theorem boundary_move (v : X.Col (q+1)) :
    X.boundary q (g.move (q+1) v) = g.move q (X.boundary q v) := by
  funext i
  obtain ⟨i,rfl⟩ := (g.perm q).surjective i
  rw [move_at]
  change (∑ j, X.bd q (g.perm q i) j * g.move (q+1) v j) =
    g.sign q i * ∑ j, X.bd q i j * v j
  rw [← Equiv.sum_comp (g.perm (q+1)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [move_at, inc]
  calc
    _ = (g.sign (q+1) j * g.sign (q+1) j) * (g.sign q i * (X.bd q i j * v j)) := by ring
    _ = _ := by rw [g.sq, one_mul]

def moveCycle (z : (X.presentation q).Cycle) : (X.presentation q).Cycle :=
  ⟨g.move (q+1) z.val, by
    change X.boundary q (g.move (q+1) z.val) = 0
    rw [boundary_move, show X.boundary q z.val = 0 from z.property]
    funext i
    simp [move]⟩

end SignedCells

variable {d L : ℕ} [NeZero L] (p : ℕ)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "q" => ((p : ℤ)+1)
local notation "V" => Directions d (q+1) → R

def coordImage (N d L : ℕ) [NeZero L] (y : OpenSet (torus (ZMod N) d L) p) :
    Submodule (ZMod N) (Directions d (q+1) → ZMod N) :=
  (image (torus (ZMod N) d L) p y).map (periods (ZMod N) d L q)

def readCycle (z : ((T).presentation q).Cycle) : V :=
  periods R d L q (((T).presentation q).proj z)

theorem coord_mem (y : OpenSet (T) p) (v : V) :
    v ∈ coordImage p N d L y ↔ ∃ z : ((T).presentation q).Cycle,
      (∀ i, y i ≠ true → z.val i = 0) ∧ readCycle p z = v := by
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    let z : ((T).presentation q).Cycle := ⟨extend (T) p y u.val, by
      rw [LinearMap.mem_ker, extend_boundary]
      exact u.property⟩
    exact ⟨z,extend_zero (T) p y u.val,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let u : OpenCells (T) p y → R := fun i => z.val i.val
    have he : extend (T) p y u = z.val := by
      funext i
      by_cases h : y i = true
      · exact extend_at (T) p y u ⟨i,h⟩
      · rw [extend_zero _ _ _ _ _ h, hz i h]
    have hu : u ∈ LinearMap.ker (openBoundary (T) p y) := by
      rw [LinearMap.mem_ker, ← extend_boundary, he]
      exact z.property
    exact ⟨_,⟨⟨u,hu⟩,rfl⟩,congrArg (periods R d L q)
      (congrArg ((T).presentation q).proj (Subtype.ext he))⟩

theorem move_supported (g : SignedCells (T)) (y : OpenSet (T) p)
    (z : ((T).presentation q).Cycle) (h : ∀ i, y i ≠ true → z.val i = 0) :
    readCycle p (g.moveCycle q z) ∈ coordImage p N d L (g.act p y) := by
  refine (coord_mem p _ _).mpr ⟨_,?_,rfl⟩
  intro i
  obtain ⟨i,rfl⟩ := (g.perm (q+1)).surjective i
  rw [g.act_apply]
  intro hi
  change g.move (q+1) z.val (g.perm (q+1) i) = 0
  rw [g.move_at, h i hi, mul_zero]

variable [NeZero N]

theorem read_at (z : ((T).presentation q).Cycle) (S : Directions d (q+1)) (x : S.val → ZMod L) :
    readCycle p z S = ∑ c : Cell d L (q+1), probe R S.val x c.val * z.val c := by
  unfold readCycle
  rw [← period_const _ S x, period, evaluate_proj]
  rfl

theorem read_move (g : SignedCells (T)) (z : ((T).presentation q).Cycle)
    (S U : Directions d (q+1)) (x : S.val → ZMod L) (y : U.val → ZMod L) (a : R)
    (h : ∀ i : Cell d L (q+1), probe R U.val y (g.perm (q+1) i).val * g.sign (q+1) i =
      a * probe R S.val x i.val) :
    readCycle p (g.moveCycle q z) U = a * readCycle p z S := by
  rw [read_at p _ U y, read_at p _ S x, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (g.perm (q+1) : Equiv.Perm (Cell d L (q+1)))
  intro i
  change _ = _ * g.move (q+1) z.val (g.perm (q+1) i)
  rw [g.move_at, ← mul_assoc (probe R U.val y _), h, mul_assoc]

end
end PolymerGas.Gauge
