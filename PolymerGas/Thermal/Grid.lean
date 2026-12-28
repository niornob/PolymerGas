import PolymerGas.Gas.Local
import PolymerGas.Thermal.TwoCuts

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)

/-- The four local weights can be chosen independently on every slice. -/
structure Slice where
  plaquette : X.cell (p+1+1) → ZMod N → ℂ
  link : X.cell (p+1) → ZMod N → ℂ
  clock : X.cell (p+1) → ZMod N → ℂ
  star : X.cell p → ZMod N → ℂ

variable {X p}

def Slice.weight (H : Slice X p) (s t : X.Col (p+1)) (n : X.Col p) :=
  ((∏ c, H.plaquette c (X.d (p+1) s c)) * ∏ b, H.clock b (s b)) *
    ((∏ a, H.star a (n a)) * ∏ b, H.link b (X.d p n b + (-1 : ZMod N) ^ (p+1) * (t b - s b)))

def Slice.op (H : Slice X p) : Op N (X.cell (p+1)) :=
  fun s t => ∑ n, H.weight s t n

variable {M : ℕ} [NeZero M] (G : ZMod M → Slice X p)

def gridW : Cell X (p+1) M → ZMod N → ℂ :=
  Sum.elim (fun c => (G c.1).plaquette c.2) (fun b => (G b.1).link b.2)

def gridV : Cell X p M → ZMod N → ℂ :=
  Sum.elim (fun b => (G b.1).clock b.2) (fun a => (G a.1).star a.2)

def gridZ := Gas.partition (D X p M) (gridW G) (gridV G) 0 0

omit [NeZero N] in
theorem grid_weight (s : ZMod M → X.Col (p+1)) (n : ZMod M → X.Col p) :
    (∏ c, gridW G c (D X p M (assemble X p M (s,n)) c)) *
    (∏ u, gridV G u (assemble X p M (s,n) u)) =
    ∏ i : ZMod M, (G i).weight (s i) (s (i+1)) (n i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type,Slice.weight,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  congr 1
  exact mul_comm _ _

theorem grid_sum :
    gridZ G = ∑ s : ZMod M → X.Col (p+1), ∏ i : ZMod M, (G i).op (s i) (s (i+1)) := by
  rw [gridZ,Gas.partition,← (assemble X p M).sum_comp,Fintype.sum_prod_type]
  simp only [dotProduct_zero,AddChar.map_zero_eq_one,one_mul,add_zero,grid_weight,Slice.op]
  exact Finset.sum_congr rfl fun s _ => (Fintype.prod_sum
    (fun i a => (G i).weight (s i) (s (i+1)) a)).symm

def refineCircle (U V T : Slice X p) (n : ℕ) (i : ZMod (n+2)) :=
  if i = 0 then U else if i = 1 then V else T

theorem grid_trace (U V T : Slice X p) (n : ℕ) :
    gridZ (refineCircle U V T n) = trace (U.op * V.op * T.op ^ n) := by
  rw [grid_sum,cyclic_pair]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro i _
  unfold refineCircle
  split_ifs <;> rfl

end
end PolymerGas.Thermal
