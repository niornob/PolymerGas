import PolymerGas.Point.Vacuum
import PolymerGas.Point.SwapWeight
import PolymerGas.Point.Endpoint

/-! Each spatial component contributes one summed local weight. The remaining character uses the full family. -/

namespace PolymerGas.Point
open Gas Quantum
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

theorem separated_weight (M : ℕ) [NeZero M] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    {G : Contact (Site X)} (hG : LocalGraph X G) {x y : Field X} (ha : G.Apart x y) :
    fieldWeight X β J K g f M (x+y) = fieldWeight X β J K g f M x * fieldWeight X β J K g f M y := by
  rw [pair_weight X β J K g f x y hG ha,vacuum X β J K g f M hb hj,mul_one]

theorem family_weight (M : ℕ) [NeZero M] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    {G : Contact (Site X)} (hG : LocalGraph X G) {I : Type} (s : Finset I) (w : I → Field X)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Apart (w i) (w j)) :
    fieldWeight X β J K g f M (∑ i ∈ s, w i) = ∏ i ∈ s, fieldWeight X β J K g f M (w i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,vacuum X β J K g f M hb hj]
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    rw [Finset.sum_insert hi,Finset.prod_insert hi,separated_weight X β J K g f M hb hj hG,
      ih (fun j hj k hk => ha j (hs hj) k (hs hk))]
    intro a b h₁ h₂ hab
    apply h₂
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hmem => ?_
    by_contra hn
    exact ha i (Finset.mem_insert_self _ _) j (hs hmem) (fun h => hi (h ▸ hmem)) a b h₁ hn hab

theorem component_trace (M : ℕ) [NeZero M] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    {G : Contact (Site X)} (hG : LocalGraph X G) :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      pointFactor X β J K =
    ∑ s : Compatible X G, (∏ i ∈ s.val.val, fieldWeight X β J K g f M i.val) *
      globalPhase X (Contact.assemble s.val).val := by
  rw [family_trace X β J K g f M hG]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (· * globalPhase X (Contact.assemble s.val).val)
    (family_weight X β J K g f M hb hj hG s.val.val (fun i => i.val) s.val.property)

end
end PolymerGas.Point
