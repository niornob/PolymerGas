import PolymerGas.Point.NearbySites

/-! The bound counts possible roots uniformly even when a displacement wraps around the torus. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L n : ℕ} [NeZero L]

theorem near_sites_card (n : ℕ) (i : TorusSite D L) :
    (nearSites n i).card ≤ sitesPerCell D * (17*(1+n))^D := by
  let C := Fin (17*(1+n))
  let V := ↥(nearSites n i)
  have he (j : V) : ∃ c : TorusSite D 1 × (Fin D → C), shapeSite j.val = c.1 ∧
      (siteCube j.val).1 = fun r => (siteCube i).1 r + (((c.2 r).val : ℤ) - (8*(1+n) : ℕ) : ℤ) := by
    have h := (Finset.mem_filter.mp j.property).2
    choose b hb using fun r => span_digit (h r)
    exact ⟨(shapeSite j.val,b),rfl,funext hb⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y heq
    have h := hf x
    rw [heq] at h
    exact Subtype.ext (shape_ext (h.1.trans (hf y).1.symm) (h.2.trans (hf y).2.symm))
  have hc := Fintype.card_le_of_injective f hi
  simpa only [V,C,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,site_card,one_pow,mul_one] using hc

theorem near_union_card (n : ℕ) (s : Finset (TorusSite D L)) :
    (s.biUnion (nearSites n)).card ≤ s.card * (sitesPerCell D * (17*(1+n))^D) :=
  Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => near_sites_card n j)

omit [NeZero L] in
theorem in_reach_mono {i j : TorusSite D L} {m : ℕ} (h : InReach n i j) (hn : n ≤ m) :
    InReach m i j := fun r => (h r).mono (by omega)

end
end PolymerGas.Point
