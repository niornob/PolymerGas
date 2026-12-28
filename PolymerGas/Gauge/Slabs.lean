import PolymerGas.Gauge.Stack

/-! The two fillings detect membership in the projected image of open homology. -/
namespace PolymerGas.Gauge
open Spacetime Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L] (p : ℕ) (m : ZMod L) (hm : m ≠ 0)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

abbrev Rep (p : ℕ) (α : ((T).presentation p).H) :=
  {z : ((T).presentation p).Cycle // ((T).presentation p).proj z = α}

abbrev PairOf (p : ℕ) (α : ((T).presentation p).H) := Rep p α × Rep p α

variable (α : ((torus (ZMod N) d L).presentation p).H)
    (y : OpenSet (torus (ZMod N) (d+1) L) p)

def admissible (r : PairOf p α) :=
  bothSlabs (T) p m (y ∘ stackEquiv R d L (p+1)) r.1.val.val r.2.val.val

def slabEvent := ∃ r : PairOf p α, admissible p m α y r

def projected := ∃ v ∈ image (A) p y, projection N d L p v = α

theorem unstack_carried (z : (A).Col (p+1+1)) :
    carried (y ∘ stackEquiv R d L (p+1)) (unstack N d L (p+1) z) ↔ carried y z := by
  constructor
  · intro h c
    obtain ⟨i,rfl⟩ := (stackEquiv R d L (p+1)).surjective c
    exact h i
  · intro h i
    exact h _

theorem projected_iff :
    projected p α y ↔
      ∃ z : ((product (T) L).presentation p).Cycle,
        carried (y ∘ stackEquiv R d L (p+1)) z.val ∧
        cutClass (T) p (0 : ZMod L) (((product (T) L).presentation p).proj z) = α := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨z,hz,rfl⟩ := (image_carried _ _ _ _).mp hv
    exact ⟨productCycle N d L p z,(unstack_carried p y z.val).mpr hz,he⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨w,rfl⟩ := productCycle_surj N d L p z
    exact ⟨_,(image_carried _ _ _ _).mpr ⟨w,(unstack_carried p y w.val).mp hz,rfl⟩,he⟩

include hm in
theorem slab_iff : slabEvent p m α y ↔ projected p α y := by
  rw [projected_iff]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    rw [← a.property]
    exact glue_slabs (T) p m hm _ a.val b.val h
  · rintro ⟨z,hy,he⟩
    have hc (i : ZMod L) : ((T).presentation p).proj (cutCycle (T) p i z) = α := by
      rw [← cut_proj,cut_independent (T) p i 0]
      exact he
    exact ⟨(⟨_,hc (-1)⟩,⟨_,hc (m-1)⟩),cut_slabs (T) p m hm _ z.val z.property hy⟩

include hm in
theorem slab_sandwich (ha : α ≠ 0) :
    (image (A) p y = ⊤ → slabEvent p m α y) ∧
    (slabEvent p m α y → image (A) p y ≠ ⊥) := by
  rw [slab_iff p m hm]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := projection_surj N d L p α
    exact ⟨v,by rw [h]; trivial,hv⟩
  · rintro ⟨v,hv,rfl⟩ h
    rw [h,Submodule.mem_bot] at hv
    exact ha (by rw [hv,map_zero])

end
end PolymerGas.Gauge
