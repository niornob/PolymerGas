import PolymerGas.Percolation.Fresh

/-! Fix every block except the current one. Both forced branches reuse the
same prefix and suffix blocks, including at rounded probabilities zero and one. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
  {w : (I → Bool) → ℝ}

theorem sample_append (u : I → Fin r → Bool) (a b : List I) (s : Finset I) (z : I → Bool) :
    sample w r u (a ++ b) s z =
      sample w r u b (a.toFinset ∪ s) (sample w r u a s z) := by
  induction a generalizing s z with
  | nil => simp [sample]
  | cons i a ih =>
    rw [List.cons_append, sample, ih, sample]
    simp

def forced (w : (I → Bool) → ℝ) (a : List I) (j : I) (b : List I) (z : I → Bool)
    (u : I → Fin r → Bool) (e : Bool) : I → Bool :=
  sample w r u b (insert j a.toFinset) (Function.update (sample w r u a ∅ z) j e)

theorem forced_le (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    (a : List I) (j : I) (b : List I) (z : I → Bool) (u : I → Fin r → Bool) :
    forced w a j b z u false ≤ forced w a j b z u true := by
  apply sample_mono u hw hl
  intro i
  by_cases h : i = j
  · subst i
    simp
  · simp only [Function.update_of_ne h, le_refl]

theorem sample_redraw (a : List I) (j : I) (b : List I) (z : I → Bool)
    (ha : j ∉ a) (hb : j ∉ b) (u : I → Fin r → Bool) (v : Fin r → Bool) :
    sample w r (Function.update u j v) (a ++ j::b) ∅ z =
      forced w a j b z u (draw r (nextBit w a.toFinset j (sample w r u a ∅ z)) v) := by
  rw [sample_append, Finset.union_empty, sample_update _ _ _ _ _ ha, sample,
    Function.update_self, sample_update _ _ _ _ _ hb]
  rfl

def changeBlock (j : I) (k : Fin r) (u : I → Fin r → Bool) :=
  Function.update u j (bitFlip k (u j))

theorem redraw_bound (j : I) (k : Fin r) (g : (I → Fin r → Bool) → ℝ)
    (q : (I → Fin r → Bool) → ℝ) (F : (I → Fin r → Bool) → Bool → ℝ)
    (hF : ∀ u, F u false ≤ F u true)
    (hg : ∀ u v, g (Function.update u j v) = F u (draw r (q u) v)) :
    blockMean (fun u => |g u - g (changeBlock j k u)|) ≤
      ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r * blockMean (fun u => F u true - F u false) := by
  have h := block_flip_bound binaryCode (bitFlip k) (fun u => cutoff r (q u)) (2^k.val)
    (binaryCode_injective r) (fun v => ⟨binaryCode_bitFlip_le k v, binaryCode_le_bitFlip_add k v⟩)
    (fun _ => (Fintype.card (I → Fin r → Bool) : ℝ)⁻¹) (fun _ : Unit => (1:ℝ))
    (fun _ => by positivity) (fun _ => by exact zero_le_one)
    (fun u e _ => F u e) (fun u _ => hF u)
  rw [redraw j]
  simp only [changeBlock, Function.update_self, Function.update_idem, hg, draw, blockMean,
    average, Finset.mul_sum]
  simpa only [Fintype.sum_unique, one_mul, div_eq_inv_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum,
    mul_assoc] using h

theorem sample_flip_bound (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) (a : List I) (j : I)
    (b : List I) (z : I → Bool) (ha : j ∉ a) (hb : j ∉ b)
    {f : (I → Bool) → ℝ} (hf : Monotone f) (k : Fin r) :
    blockMean (fun u => |f (sample w r u (a ++ j::b) ∅ z) -
      f (sample w r (changeBlock j k u) (a ++ j::b) ∅ z)|) ≤
      ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r *
        blockMean (fun u : I → Fin r → Bool =>
          f (forced w a j b z u true) - f (forced w a j b z u false)) :=
  redraw_bound j k (fun u => f (sample w r u (a ++ j::b) ∅ z))
    (fun u => nextBit w a.toFinset j (sample w r u a ∅ z))
    (fun u e => f (forced w a j b z u e)) (fun u => hf (forced_le hw hl a j b z u))
    (fun u v => congrArg f (sample_redraw a j b z ha hb u v))

end
end PolymerGas.Percolation
