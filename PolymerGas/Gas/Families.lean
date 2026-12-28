import PolymerGas.Gas.Activities
import PolymerGas.Gas.Closed

/-! The fixed-background polymer sum in unordered form. Canonical linking is
evaluated only after both homology constraints have been checked. -/

namespace PolymerGas.Gas
open Contact ZMod
open scoped Classical
noncomputable section

theorem Contact.sum_families {I J R : Type} [Fintype I] [CommRing R]
    {A : Matrix J I R} {G : Contact I} (loc : G.LocalRows A)
    (v : Set (I → R)) [Fintype v] [Fintype (G.Family A)] (h : ∀ x ∈ v, A.mulVecLin x = 0)
    (f : (I → R) → ℂ) (hf : ∀ x ∉ v, f x = 0) :
    ∑ x : v, f x.val = ∑ s : G.Family A, f (assemble s).val := by
  let pack := fun x : v => decompose loc (⟨x.val, h x.val x.property⟩ : Cycle A)
  have inv (x : v) : (assemble (pack x)).val = x.val :=
    congrArg Subtype.val (assemble_decompose loc _)
  have inj : Function.Injective pack := by
    intro x y he
    apply Subtype.ext
    rw [← inv x, ← inv y, he]
  refine Fintype.sum_of_injective pack inj _ _ ?_ (fun x => congrArg f (inv x).symm)
  intro s hs
  apply hf
  intro hv
  apply hs
  exact ⟨⟨(assemble s).val, hv⟩, decompose_assemble loc s⟩

theorem Contact.assemble_sum {I J R : Type} [Fintype I] [CommRing R]
    {A : Matrix J I R} {G : Contact I} (s : G.Family A) :
    assemble s = ∑ a ∈ s.val, (⟨a.val, a.property.1⟩ : Cycle A) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  rfl

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
  (q : (Y.presentation p).Cycle) (r : (X.presentation p).Cycle)

def phase (m : Y.Col (p+1+1)) (e : X.Col (p+1)) : ℂ :=
  if hm : m ∈ magneticClass Y p q.val then
    if he : e ∈ electricClass X p r.val then
      stdAddChar (-((Y.intersections p).canonical (magneticDiff Y p q.val ⟨m, hm⟩)
        (electricDiff X p r.val ⟨e, he⟩)))
    else 0
  else 0

variable (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  {G : Contact (Y.cell (p+1+1))} {H : Contact (X.cell (p+1))}
  [Fintype (G.Family (Y.bd (p+1+1)))] [Fintype (H.Family (X.bd p))]
  (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))

set_option synthInstance.maxSize 256 in
include hm he in
theorem families (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p q.val r.val W V =
      ∑ s : G.Family (Y.bd (p+1+1)), ∑ t : H.Family (X.bd p),
        (∏ a ∈ s.val, wtM W (Y.vartheta (p+1+1) a.val)) * (∏ b ∈ t.val, wtE V b.val) *
          phase Y p q r (assemble s).val (assemble t).val := by
  have mc (m) (h : m ∈ magneticClass Y p q.val) : (Y.bd (p+1+1)).mulVecLin m = 0 := by
    obtain ⟨z, rfl, _⟩ := (magneticClass_iff Y p q m).mp h
    exact z.property
  have ec (e) (h : e ∈ electricClass X p r.val) : (X.bd p).mulVecLin e = 0 := by
    obtain ⟨z, rfl, _⟩ := (electricClass_iff p r e).mp h
    exact z.property
  let f := fun m e => wtM W (Y.vartheta (p+1+1) m) * wtE V e * phase Y p q r m e
  calc
    _ = ∑ m : magneticClass Y p q.val, ∑ e : electricClass X p r.val, f m.val e.val := by
      rw [closed Y p q.val r.val W V hw hv]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro e _
      simp only [f, phase, dif_pos m.property, dif_pos e.property]
    _ = ∑ s : G.Family (Y.bd (p+1+1)), ∑ e : electricClass X p r.val, f (assemble s).val e.val := by
      refine sum_families hm (magneticClass Y p q.val) mc (fun m => ∑ e : electricClass X p r.val, f m e.val) ?_
      intro m hn
      simp [f, phase, hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [sum_families he (electricClass X p r.val) ec (f (assemble s).val) (by intro e hn; simp [f, phase, hn])]
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [f]
      rw [wtM_family Y p W hw s, wtE_family p V hv t]

end
end PolymerGas.Gas
