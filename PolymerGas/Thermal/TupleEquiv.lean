import PolymerGas.Thermal.TupleTransfer

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Cluster
variable {b B a r N D L k q n : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {c : ZMod B} {C : TimeCover b B a}
    (h : (k : ℤ)+1+1+(q+1)+1 = D)

def tupleAnchor (w : CircleTuple h N L b a n) : ZMod b :=
  (footprint_nonempty (w.val 0)).choose

theorem anchor_mem (w : CircleTuple h N L b a n) :
    tupleAnchor h w ∈ footprint (w.val 0) :=
  (footprint_nonempty (w.val 0)).choose_spec

theorem anchor_lift (C : TimeCover b B a) (hb : 8*L ≤ b)
    (w : CircleTuple h N L b a n) (i : Bool) :
    ∃ z : CircleTuple h N L B a n, ∀ j,
      LabelMatch C (tupleRadius L) (sheet B i (tupleAnchor h w)) (z.val j) (w.val j) :=
  tuple_lift_exists h C hb w _ (by rw [sheet_projects]; exact anchor_mem h w)

theorem lifted_center {w : CircleTuple h N L b a n} {z : CircleTuple h N L B a n}
    (hb : 8*L ≤ b) (i : Bool)
    (hz : ∀ j, LabelMatch C (tupleRadius L) (sheet B i (tupleAnchor h w)) (z.val j) (w.val j)) :
    ∀ v ∈ footprint (z.val 0), C.coarse v = tupleAnchor h w →
      sheet B i (tupleAnchor h w) = v := by
  intro v hv he
  have hr := radius_fits (NeZero.pos L) hb
  exact project_inj C.coarse (by omega) ((hz 0).on_band v hv)
    ((sheet_projects C.coarse i _).trans he.symm)

theorem tuple_equiv (C : TimeCover b B a) (hb : 8*L ≤ b) :
    ∃ e : Bool × CircleTuple h N L b a n ≃ CircleTuple h N L B a n,
      ∀ i w j, LabelMatch C (tupleRadius L) (sheet B i (tupleAnchor h w))
        ((e (i,w)).val j) (w.val j) := by
  let f := fun x : Bool × CircleTuple h N L b a n => (anchor_lift h C hb x.2 x.1).choose
  have hf (i : Bool) (w : CircleTuple h N L b a n) := (anchor_lift h C hb w i).choose_spec
  have hinj : Function.Injective f := by
    rintro ⟨i,w⟩ ⟨j,v⟩ he
    have hi := hf i w
    have hj := hf j v
    change ∀ l, LabelMatch C (tupleRadius L) (sheet B i (tupleAnchor h w)) ((f (i,w)).val l) (w.val l) at hi
    rw [he] at hi
    have hv : w = v := Subtype.ext (funext fun l => (hi l).lower (hj l))
    subst v
    obtain ⟨y,hy,hy'⟩ := (hi 0).preimage _ (anchor_mem h w)
    have heq := (lifted_center h hb i hi y hy hy').trans (lifted_center h hb j hj y hy hy').symm
    have hij : i = j := congrArg Prod.fst ((sheets_bijective C.twice).1
      (show sheet B (i,tupleAnchor h w).1 (i,tupleAnchor h w).2 =
        sheet B (j,tupleAnchor h w).1 (j,tupleAnchor h w).2 from heq))
    exact Prod.ext hij rfl
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨w,v,hw⟩ := tuple_project_exists h C hb z
    obtain ⟨y,hy,hy'⟩ := (hw 0).preimage _ (anchor_mem h w)
    obtain ⟨i,hi,_⟩ := two_sheets C.coarse C.twice y
    rw [hy'] at hi
    have hs := ((hw 0).on_band y hy).symm
    rw [← hi] at hs
    refine ⟨(i,w),Subtype.ext (funext fun j => ((hf i w j).upper (hw j) hs ?_))⟩
    have := NeZero.pos L
    unfold tupleRadius
    omega
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

end
end PolymerGas.Thermal
