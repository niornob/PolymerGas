import PolymerGas.Cubical.Dual
import PolymerGas.Gas.Closures

/-! The geometric closure is independent of coefficients. In particular,
a repeated endpoint survives as a face even when its incidence is zero. -/

namespace PolymerGas.Cubical

variable {d L : ℕ}

def IsFace (a c : Cube d L) : Prop :=
  a.2 ⊆ c.2 ∧ ∀ j, a.1 j = c.1 j ∨
    (j ∈ c.2 ∧ j ∉ a.2 ∧ a.1 j = c.1 j + 1)

theorem IsFace.refl (c : Cube d L) : IsFace c c := ⟨Finset.Subset.refl _, fun _ => .inl rfl⟩

theorem IsFace.trans {a b c : Cube d L} (h : IsFace a b) (k : IsFace b c) :
    IsFace a c := by
  refine ⟨h.1.trans k.1, fun j => ?_⟩
  rcases h.2 j with ha | ⟨hb, ha, he⟩
  · rw [ha]
    rcases k.2 j with he | ⟨hc, hb, he⟩
    · exact .inl he
    · exact .inr ⟨hc, mt (@h.1 j) hb, he⟩
  · have hbc := (k.2 j).resolve_right (fun hj => hj.2.1 hb)
    exact .inr ⟨k.1 hb, ha, he.trans (by rw [hbc])⟩

theorem endpoint_face (c : Cube d L) (i : Fin d) (hi : i ∈ c.2) (t : ZMod L)
    (ht : t = 0 ∨ t = 1) : IsFace (face c i t) c := by
  refine ⟨Finset.erase_subset _ _, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    rcases ht with rfl | rfl <;> simp [face, hi]
  · left
    simp [face, h]

theorem entry_face {R : Type} [CommRing R] {a c : Cube d L}
    (h : entry R a c ≠ 0) : IsFace a c := by
  by_contra hn
  apply h
  unfold entry diff
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ c.2
  · have h₀ : face c i 0 ≠ a := fun e => hn (e ▸ endpoint_face c i hi 0 (.inl rfl))
    have h₁ : face c i 1 ≠ a := fun e => hn (e ▸ endpoint_face c i hi 1 (.inr rfl))
    simp [h₀, h₁]
  · simp [coeff, hi]

def contact (d L : ℕ) (p : ℤ) : Gas.Contact (Cell d L p) :=
  Gas.Contact.ofClosures (fun c => {a | IsFace a c.val}) (fun c => ⟨c.val, IsFace.refl _⟩)

theorem meet_iff_vertex {p : ℤ} (a c : Cell d L p) :
    (contact d L p).meet a c ↔ ∃ x : Vertex d L, IsFace (x, ∅) a.val ∧ IsFace (x, ∅) c.val := by
  constructor
  · rintro ⟨b, ha, hc⟩
    have h : IsFace (b.1, ∅) b := ⟨Finset.empty_subset _, fun _ => .inl rfl⟩
    exact ⟨b.1, h.trans ha, h.trans hc⟩
  · rintro ⟨x, ha, hc⟩
    exact ⟨(x, ∅), ha, hc⟩

variable (R : Type) [CommRing R] (d L : ℕ) [NeZero L] (p : ℤ)

theorem localRows : (contact d L (p+1)).LocalRows ((torus R d L).bd p) := by
  intro a c b hc hb
  exact ⟨a.val, entry_face (R := R) hc, entry_face (R := R) hb⟩

theorem dual_localRows : (contact d L (d-p)).LocalRows ((dual R d L).bd p) := by
  have he (a : Cell d L (d-(p+1))) (c : Cell d L (d-p))
      (h : dualEntry R a.val c.val ≠ 0) : IsFace a.val c.val := by
    apply entry_face (R := R)
    intro hz
    exact h (by rw [dualEntry, hz, mul_zero])
  intro a c b hc hb
  exact ⟨a.val, he a c hc, he a b hb⟩

end PolymerGas.Cubical
