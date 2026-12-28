import PolymerGas.Activity.Split

/-! The zero-background phase is extended by zero off the two boundary groups. -/

namespace PolymerGas.Activity
open Gas ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
    (u : Y.Col (p+1+1)) (v : X.Col (p+1))

def neutral := phase Y p 0 0 u v

theorem neutral_norm : ‖neutral Y p u v‖ ≤ 1 := by
  unfold neutral phase
  split
  · split <;> simp [AddChar.norm_apply]
  · simp

theorem neutral_exact (a : (Y.presentation p).B) (b : (X.presentation p).B) :
    neutral Y p a.val.val b.val.val =
      stdAddChar (-((Y.intersections p).canonical a b)) := by
  have ha : a.val.val ∈ magneticClass Y p 0 := by
    obtain ⟨t,ht⟩ := a.property
    exact ⟨t,by rw [sub_zero]; exact congrArg Subtype.val ht⟩
  have hb : b.val.val ∈ electricClass X p 0 := by
    obtain ⟨t,ht⟩ := b.property
    exact ⟨t,by rw [sub_zero]; exact congrArg Subtype.val ht⟩
  have ea : magneticDiff Y p 0 ⟨a.val.val,ha⟩ = a := by
    apply Subtype.ext
    apply Subtype.ext
    rw [magneticDiff_val]
    exact sub_zero _
  have eb : electricDiff X p 0 ⟨b.val.val,hb⟩ = b := by
    apply Subtype.ext
    apply Subtype.ext
    rw [electricDiff_val]
    exact sub_zero _
  change phase Y p 0 0 _ _ = _
  unfold phase
  erw [dif_pos ha,dif_pos hb,ea,eb]

theorem neutral_zero : neutral Y p 0 0 = 1 := by
  have hh := neutral_exact Y p 0 0
  change neutral Y p 0 0 = stdAddChar (-((Y.intersections p).canonicalBilin 0 0)) at hh
  simpa only [map_zero,LinearMap.zero_apply,neg_zero,AddChar.map_zero_eq_one] using hh

theorem neutral_support (hn : neutral Y p u v ≠ 0) :
    (∃ a : (Y.presentation p).B, a.val.val = u) ∧
    (∃ b : (X.presentation p).B, b.val.val = v) := by
  have ha : u ∈ magneticClass Y p 0 := by
    by_contra he
    exact hn (dif_neg he)
  have hb : v ∈ electricClass X p 0 := by
    by_contra he
    apply hn
    unfold neutral phase
    erw [dif_pos ha,dif_neg he]
  exact ⟨⟨magneticDiff Y p 0 ⟨u,ha⟩,by rw [magneticDiff_val]; exact sub_zero _⟩,
    ⟨electricDiff X p 0 ⟨v,hb⟩,by rw [electricDiff_val]; exact sub_zero _⟩⟩

theorem neutral_shift (a : (Y.presentation p).B) (b : (X.presentation p).B)
    (hn : neutral Y p u v = 0) : neutral Y p (u+a.val.val) (v+b.val.val) = 0 := by
  by_contra he
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := neutral_support Y p _ _ he
  have hm : (c-a).val.val = u := by
    change c.val.val - a.val.val = u
    rw [hc,add_sub_cancel_right]
  have hel : (d-b).val.val = v := by
    change d.val.val - b.val.val = v
    rw [hd,add_sub_cancel_right]
  rw [← hm,← hel,neutral_exact] at hn
  have ht := congrArg norm hn
  simp [AddChar.norm_apply] at ht

end
end PolymerGas.Activity
