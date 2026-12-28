import PolymerGas.Cubical.Vertices
import PolymerGas.Cubical.TimeFilling

/-! The only obstruction in physical degree one on the cylinder is the
signed sum of the vertical coefficients at a single time cut. -/
namespace PolymerGas.Cubical
open Matrix Spacetime
open scoped Classical
noncomputable section

variable {d L M : ℕ} [NeZero L] [NeZero M] {R : Type} [CommRing R]

def timeCut (R : Type) [CommRing R] (d L M : ℕ) [NeZero L] :
    Spacetime.Col (torus R d L) 0 M :=
  levels (torus R d L) 0 0 (fun i _ => if i = -1 then 1 else 0)

theorem timeCut_closed :
    (product (torus R d L) M).d 0 (timeCut R d L M) = 0 := by
  rw [product_d]
  funext c
  rcases c with ⟨i,b⟩ | ⟨i,a⟩
  · rw [D_horizontal]
    change (torus R d L).d 1 0 b = 0
    rw [map_zero]; rfl
  · rw [D_vertical]
    change (torus R d L).d 0 (fun _ => if i = -1 then 1 else 0) a +
      (-1 : R)^(0+1 : ℤ).natAbs * (0-0) = 0
    rw [constant_closed, sub_self, mul_zero, add_zero]; rfl

theorem timeCut_pair (z : Spacetime.Col (torus R d L) 0 M) :
    timeCut R d L M ⬝ᵥ z = ∑ a, z (.inr (-1,a)) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [timeCut, levels, Spacetime.assemble, ite_mul]

def timeGradient (X : Cellular R) (q : ℤ) (f : ZMod M → X.Col q) :
    Spacetime.Col X q M :=
  levels X q (fun i => X.d q (f i))
    (fun i => (-1 : R)^q.natAbs • (f (i+1) - f i))

def previousBoundary (X : Cellular R) (p q : ℤ) (h : q = p+1)
    (z : X.Col q) : X.Col p :=
  X.boundary p (cast (congrArg X.Col h) z)

theorem gradient_pair (X : Cellular R) (p q : ℤ) (h : q = p+1)
    (z : Spacetime.Col X q M) (f : ZMod M → X.Col q)
    (hz : previousBoundary (product X M) p q h z = 0) : timeGradient X q f ⬝ᵥ z = 0 := by
  subst q
  change (product X M).boundary p z = 0 at hz
  have he := (product X M).stokes p (levels X p f 0) z
  rw [hz, dotProduct_zero, product_d] at he
  refine Eq.trans ?_ he
  refine congrArg (fun u => u ⬝ᵥ z) ?_
  funext c
  rcases c with ⟨i,b⟩ | ⟨i,a⟩
  · rfl
  · rw [D_vertical]
    change _ = X.d p 0 a + _
    rw [map_zero, Pi.zero_apply, zero_add]
    rfl

theorem circle_decomposition (B : Box d L) (w : Spacetime.Col (torus R d L) 0 M)
    (hw : ∀ c, whole (torus R d L) (InBox B) 1 M c →
      (product (torus R d L) M).d 0 w c = 0) :
    ∃ (g : ZMod M → (torus R d L).Col 0) (k : R),
      ∀ a, whole (torus R d L) (InBox B) 0 M a →
        w a = timeGradient (torus R d L) 0 g a + k * timeCut R d L M a := by
  let X := torus R d L
  have hc (i : ZMod M) : ∀ c, InBox B 2 c → X.d 1 (hor X 0 w i) c = 0 := by
    intro c h
    have e := hw (.inl (i,c)) ⟨trivial,h⟩
    rw [product_d, D_horizontal] at e
    exact e
  choose h hh using fun i => box_exact R B 0 (by decide) (hor X 0 w i) (hc i)
  let r (i : ZMod M) := vert X 0 w i - (h (i+1) - h i)
  have hr (i : ZMod M) : ∀ b, InBox B 1 b → X.d 0 (r i) b = 0 := by
    intro b hb
    have ht := hw (.inr (i,b)) ⟨trivial,hb⟩
    rw [product_d, D_vertical] at ht
    unfold r
    rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, hh (i+1) b hb, hh i b hb]
    simpa [hor, vert, sub_eq_add_neg, X] using ht
  choose k hk using fun i => box_constant B (r i) (hr i)
  let f (i : ZMod M) : X.Col 0 := h i + fun _ => arc k i
  refine ⟨f, ∑ i, k i, ?_⟩
  rintro (⟨i,b⟩ | ⟨i,a⟩) ⟨_,hb⟩
  · change hor X 0 w i b = X.d 0 (h i + fun _ => arc k i) b + _ * 0
    rw [map_add, Pi.add_apply, constant_closed, Pi.zero_apply, hh i b hb, mul_zero,
      add_zero, add_zero]
  · have he := hk i a hb
    change vert X 0 w i a - (h (i+1) a - h i a) = k i at he
    change vert X 0 w i a = (-1 : R)^0 *
      ((h (i+1) a + arc k (i+1)) - (h i a + arc k i)) +
      (∑ j, k j) * (if i = -1 then 1 else 0)
    rw [pow_zero, one_mul, add_sub_add_comm,
      arc_step, mul_ite, mul_one, mul_zero]
    rw [← he]
    ring

theorem circle_one_iff {N : ℕ} [NeZero N] (B : Box d L)
    (z : Spacetime.Col (torus (ZMod N) d L) 0 M)
    (hz : previousBoundary (product (torus (ZMod N) d L) M) (-1) 0 (by decide) z = 0)
    (hs : Supported (whole (torus (ZMod N) d L) (InBox B) 0 M) z) :
    (∃ y : Spacetime.Col (torus (ZMod N) d L) 1 M,
      Supported (whole (torus (ZMod N) d L) (InBox B) 1 M) y ∧
      (product (torus (ZMod N) d L) M).boundary 0 y = z) ↔
      ∑ a, z (.inr (-1,a)) = 0 := by
  let X := torus (ZMod N) d L
  rw [← timeCut_pair]
  constructor
  · rintro ⟨y,_,rfl⟩
    have e := (product (torus (ZMod N) d L) M).stokes 0 (timeCut (ZMod N) d L M) y
    rw [timeCut_closed, zero_dotProduct] at e
    exact e.symm
  · intro ht
    apply fill_of_orthogonal (X := product X M) (p := 0) _ z
    intro w hw
    obtain ⟨g,k,hg⟩ := circle_decomposition B w hw
    have he : (timeGradient X 0 g + k • timeCut (ZMod N) d L M) ⬝ᵥ z = 0 := by
      rw [add_dotProduct, smul_dotProduct, ht, smul_zero, add_zero]
      exact gradient_pair X (-1) 0 (by decide) z g hz
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : z c = 0
    · simp [hc]
    · rw [hg c (hs c hc)]
      rfl

end
end PolymerGas.Cubical
