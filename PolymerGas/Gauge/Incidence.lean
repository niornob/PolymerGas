import PolymerGas.Cubical.Omitted
import PolymerGas.Cubical.Closure

/-! A P-cell sees at most 2(d−P) plaquettes. Each of them contributes
at most 2P+1 other faces to the forbidden neighborhood. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section

variable {d L : ℕ} [NeZero L] {q : ℤ}

def cofaces (a : Cell d L q) := Finset.univ.filter fun c : Cell d L (q+1) =>
  IsFace a.val c.val

def allFaces (c : Cell d L (q+1)) := Finset.univ.filter fun a : Cell d L q =>
  IsFace a.val c.val

theorem mem_cofaces (a : Cell d L q) (c : Cell d L (q+1)) :
    c ∈ cofaces a ↔ IsFace a.val c.val := by simp [cofaces]

theorem mem_faces (a : Cell d L q) (c : Cell d L (q+1)) :
    a ∈ allFaces c ↔ IsFace a.val c.val := by simp [allFaces]

theorem faces_card (c : Cell d L (q+1)) :
    (allFaces c).card ≤ 2 * (q+1).toNat := by
  let f := fun u : c.val.2 × Bool => face c.val u.1.val (if u.2 then 1 else 0)
  have he : (allFaces c).image Subtype.val ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,u,hu⟩ := facet_form a c ((mem_faces a c).mp ha)
    exact Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,hu.symm⟩
  have hb := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
  refine hb.trans (Finset.card_image_le.trans ?_)
  have hc : c.val.2.card = (q+1).toNat := by simpa using congrArg Int.toNat c.property
  simp [Fintype.card_prod,hc,mul_comm]

theorem cofaces_card (a : Cell d L q) :
    (cofaces a).card ≤ 2 * ((d : ℤ)-q).toNat := by
  let f := fun u : (partner a.val).2 × Bool =>
    inversePartner (face (partner a.val) u.1.val (1 - if u.2 then 1 else 0))
  have he : (cofaces a).image Subtype.val ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,u,hu⟩ := facet_form a c ((mem_cofaces a c).mp hc)
    obtain ⟨hi,hf⟩ := (face_duality _ _ _ _).mp ⟨i.property,hu.symm⟩
    refine Finset.mem_image.mpr ⟨(⟨i.val,hi⟩,u),Finset.mem_univ _,?_⟩
    exact (congrArg inversePartner hf).trans (inverse_partner c.val)
  have hb := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
  refine hb.trans (Finset.card_image_le.trans ?_)
  have ha : (partner a.val).2.card = ((d : ℤ)-q).toNat := by
    simpa using congrArg Int.toNat (Cubical.pairing d L q a).property
  simp [Fintype.card_prod,ha,mul_comm]

def conflict (a b : Cell d L q) := a = b ∨ ¬ Disjoint (cofaces a) (cofaces b)

theorem conflict_card (S : Finset (Cell d L q)) (a : Cell d L q) :
    (S.filter (conflict a)).card ≤ 1 + 2 * ((d : ℤ)-q).toNat * (2 * (q+1).toNat - 1) := by
  let f := fun c : Cell d L (q+1) => (allFaces c).erase a
  have hs : S.filter (conflict a) ⊆ insert a ((cofaces a).biUnion f) := by
    intro b hb
    by_cases h : b = a
    · exact Finset.mem_insert.mpr (.inl h)
    obtain ⟨c,hc,hb'⟩ := Finset.not_disjoint_iff.mp
      ((Finset.mem_filter.mp hb).2.resolve_left (Ne.symm h))
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨c,hc,Finset.mem_erase.mpr ⟨h,(mem_faces b c).mpr ((mem_cofaces b c).mp hb')⟩⟩))
  have hf (c) (hc : c ∈ cofaces a) : (f c).card ≤ 2 * (q+1).toNat - 1 := by
    rw [show f c = _ from rfl, Finset.card_erase_of_mem
      ((mem_faces a c).mpr ((mem_cofaces a c).mp hc))]
    exact Nat.sub_le_sub_right (faces_card c) _
  refine (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans ?_)
  rw [add_comm]
  exact Nat.add_le_add_left ((Finset.card_biUnion_le_card_mul _ _ _ hf).trans
    (Nat.mul_le_mul_right _ (cofaces_card a))) _

end
end PolymerGas.Gauge
