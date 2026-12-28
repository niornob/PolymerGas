import PolymerGas.Gas.Phases

/-! Fourier resolution into sectors. Each sector here uses finite unordered families. -/

namespace PolymerGas.Gas
open Contact ZMod
open scoped Classical
noncomputable section

def Contact.asCycle {I J R : Type} [Fintype I] [CommRing R] {G : Contact I}
    {A : Matrix J I R} (x : G.Polymer A) : Cycle A := ⟨x.val, x.property.1⟩

def separated {I J I' J' R : Type} [CommRing R] [Fintype I] [Fintype I']
    {G : Contact I} {H : Contact I'} {A : Matrix J I R} {B : Matrix J' I' R}
    [Fintype (G.Family A)] [Fintype (H.Family B)]
    (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ)
    (pair : G.Polymer A → H.Polymer B → ℂ) : ℂ :=
  ∑ s : G.Family A, ∑ t : H.Family B, (∏ i ∈ s.val, w i) * (∏ j ∈ t.val, v j) *
    ∏ i ∈ s.val, ∏ j ∈ t.val, pair i j

variable {N : ℕ} [Fact N.Prime] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)
  (F : Link (Y.intersections p))
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  (G : Contact (Y.cell (p+1+1))) (H : Contact (X.cell (p+1)))
  [Fintype (G.Family (Y.bd (p+1+1)))] [Fintype (H.Family (X.bd p))]

set_option synthInstance.maxSize 256

def sector (l : Module.Dual (ZMod N) (Y.presentation p).H)
    (k : Module.Dual (ZMod N) (X.presentation p).H) : ℂ :=
  stdAddChar (-(F.form a b)) *
    separated (G := G) (H := H) (A := Y.bd (p+1+1)) (B := X.bd p)
      (activityM F.form b asCycle (l.comp (Y.presentation p).proj)
        (fun i => wtM W (Y.vartheta (p+1+1) i.val)))
      (activityE F.form a asCycle (k.comp (X.presentation p).proj) (fun j => wtE V j.val))
      (cross F.form asCycle asCycle)

private theorem finiteH (A : Presentation (ZMod N)) [Finite A.Cycle] : Finite A.H :=
  Finite.of_surjective A.proj (LinearMap.range_eq_top.mp A.B.range_mkQ)

def magneticDual : Fintype (Module.Dual (ZMod N) (Y.presentation p).H) := by
  letI : Finite (Y.presentation p).Cycle :=
    inferInstanceAs (Finite ↥(LinearMap.ker (Y.boundary (p+1+1))))
  letI := finiteH (Y.presentation p)
  exact dualFintype N _

def electricDual (X : Cellular (ZMod N)) (p : ℤ) :
    Fintype (Module.Dual (ZMod N) (X.presentation p).H) := by
  letI : Finite (X.presentation p).Cycle :=
    inferInstanceAs (Finite ↥(LinearMap.ker (X.boundary p)))
  letI := finiteH (X.presentation p)
  exact dualFintype N _

attribute [local instance] magneticDual electricDual

set_option maxHeartbeats 600000 in

theorem unordered_resolution (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p a.val b.val W V =
      ((Fintype.card (Module.Dual (ZMod N) (Y.presentation p).H) : ℂ) *
        (Fintype.card (Module.Dual (ZMod N) (X.presentation p).H) : ℂ))⁻¹ *
      ∑ l : Module.Dual (ZMod N) (Y.presentation p).H,
        ∑ k : Module.Dual (ZMod N) (X.presentation p).H,
          stdAddChar (-l ((Y.presentation p).proj a) - k ((X.presentation p).proj b)) *
            sector Y p a b F W V G H l k := by
  let m : G.Family (Y.bd (p+1+1)) → (Y.presentation p).Cycle := fun s => assemble s
  let e : H.Family (X.bd p) → (X.presentation p).Cycle := fun t => assemble t
  let x := fun s : G.Family (Y.bd (p+1+1)) => (Y.presentation p).proj (assemble s)
  let y := fun t : H.Family (X.bd p) => (X.presentation p).proj (assemble t)
  let w := fun (s : G.Family (Y.bd (p+1+1))) (t : H.Family (X.bd p)) =>
    (∏ i ∈ s.val, wtM W (Y.vartheta (p+1+1) i.val)) * (∏ j ∈ t.val, wtE V j.val) *
      stdAddChar (-(F.form (m s - a) (e t - b)))
  calc
    _ = ∑ s, ∑ t, w s t * indicator (x s) ((Y.presentation p).proj a) *
        indicator (y t) ((X.presentation p).proj b) := by
      rw [families Y p a b W V hm he hw hv]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      rw [phase_indicator Y p a b F (assemble s) (assemble t)]
      simp only [w, x, y, m, e, mul_assoc]
    _ = _ := by
      rw [resolve_pair N]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [sector, separated, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [w, x, y, m, e]
      rw [assemble_sum s, assemble_sum t]
      exact sector_factor F.form a b asCycle asCycle (l.comp (Y.presentation p).proj)
        (k.comp (X.presentation p).proj) (fun i => wtM W (Y.vartheta (p+1+1) i.val))
        (fun j => wtE V j.val) s.val t.val

end
end PolymerGas.Gas
