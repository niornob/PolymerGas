import PolymerGas.Activity.Span

/-! A coordinate count for one species of roots about a test site of either species. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {L m D n : ℕ} {p q : ℤ}

private theorem digit {x y : ZMod L} (h : Span (2*n+4) x y) :
    ∃ a : Fin (12*(1+n)), y = x + (((a.val : ℤ) - (2*n+4 : ℕ)) : ℤ) := by
  obtain ⟨k,hl,hu,he⟩ := h
  let a : Fin (12*(1+n)) := ⟨(k + (2*n+4 : ℕ)).toNat, by omega⟩
  have ha : (a.val : ℤ) - (2*n+4 : ℕ) = k := by unfold a; simp only; omega
  exact ⟨a,by rw [ha,he]⟩

def capacity (D n : ℕ) := 2^D * (12*(1+n))^(D+1)

variable [NeZero L] [NeZero m]

def nearRoots (q : ℤ) (n : ℕ) (a : Site D L p m) :=
  Finset.univ.filter fun b : Site D L q m => Close (2*n+4) a b

theorem near_card (q : ℤ) (n : ℕ) (a : Site D L p m) :
    (nearRoots q n a).card ≤ capacity D n := by
  let C := Fin (12*(1+n))
  let V := ↥(nearRoots q n a)
  have he (j : V) : ∃ c : C × (Fin D → C) × Finset (Fin D),
      block j.val = block a + (((c.1.val : ℤ) - (2*n+4 : ℕ)) : ℤ) ∧
      space j.val = (fun r => (space a).1 r + ((((c.2.1 r).val : ℤ) - (2*n+4 : ℕ)) : ℤ),c.2.2) := by
    have h := (Finset.mem_filter.mp j.property).2
    obtain ⟨i,hi⟩ := digit h.1
    choose b hb using fun r => digit (h.2 r)
    exact ⟨(i,b,(space j.val).2),hi,Prod.ext (funext hb) rfl⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y heq
    have h := hf x
    rw [heq] at h
    exact Subtype.ext (site_ext (h.1.trans (hf y).1.symm) (h.2.trans (hf y).2.symm))
  have hc := Fintype.card_le_of_injective f hi
  simp only [V, C, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_finset, Fintype.card_fin] at hc
  refine hc.trans_eq ?_
  rw [capacity, pow_succ]
  ring

def candidates (q : ℤ) (n : ℕ) (U : Finset (Site D L p m)) := U.biUnion (nearRoots q n)

theorem candidates_card (q : ℤ) (n : ℕ) (U : Finset (Site D L p m)) :
    (candidates q n U).card ≤ U.card * capacity D n :=
  Finset.card_biUnion_le_card_mul U _ _ (fun j _ => near_card q n j)

theorem candidate {U : Finset (Site D L p m)} {a : Site D L p m} {b : Site D L q m}
    (ha : a ∈ U) (h : Close (2*n+4) a b) : b ∈ candidates q n U :=
  Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

end
end PolymerGas.Activity
