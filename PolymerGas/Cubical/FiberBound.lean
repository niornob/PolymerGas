import PolymerGas.Geometry.Dual

namespace PolymerGas.Cubical

/-- A map that reaches every target from the support of `f` has at least as
many support points as targets. -/
theorem fiber_bound {A B R : Type} [Fintype A] [Fintype B] [CommRing R]
    [DecidableEq R] (f : A → R) (g : A → B)
    (h : ∀ b, ∃ a, f a ≠ 0 ∧ g a = b) :
    Fintype.card B ≤ (Finset.univ.filter (fun a => f a ≠ 0)).card := by
  classical
  let witness : B → A := fun b => Classical.choose (h b)
  have hw (b : B) : f (witness b) ≠ 0 ∧ g (witness b) = b :=
    Classical.choose_spec (h b)
  have hinj : Function.Injective witness := by
    intro b₁ b₂ heq
    have hb₁ := (hw b₁).2
    have hb₂ := (hw b₂).2
    rw [← hb₁, ← hb₂, heq]
  calc
    Fintype.card B ≤ Fintype.card {a : A // f a ≠ 0} :=
      Fintype.card_le_of_injective (fun b => ⟨witness b, (hw b).1⟩)
        (fun b₁ b₂ heq => hinj (Subtype.ext_iff.mp heq))
    _ = (Finset.univ.filter (fun a => f a ≠ 0)).card := by
      rw [Fintype.card_subtype]

/-- A function on a finite cyclic group that is invariant under one step is
constant, including for the one point circle. -/
theorem same_on_circle {L : ℕ} [NeZero L] {α : Type} (f : ZMod L → α)
    (h : ∀ x, f (x + 1) = f x) (x : ZMod L) : f x = f 0 := by
  have step : ∀ n : ℕ, f (n : ZMod L) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      rw [h (n : ZMod L), ih]
  rw [← ZMod.natCast_zmod_val x]
  exact step x.val

end PolymerGas.Cubical
