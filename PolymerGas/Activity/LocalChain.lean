import PolymerGas.Activity.Hits
import PolymerGas.Activity.Rooted

/-! Connected closed fine labelings below the spatial cutoff. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} (G : Grid X D L) (T : TimeBlocks M m) (d : Bool) (p : ℤ)

abbrev Small := {x : Spacetime.Col X (p+1) M //
  (product X M).boundary p x = 0 ∧ x ≠ 0 ∧ (G.fineContact T d (p+1)).Connected x ∧
  8 * (roots G T d x).card < L}

variable {G T d p}

def supp (x : Small G T d p) := roots G T d x.val

omit [NeZero N] in
theorem supp_nonempty (x : Small G T d p) : (supp x).Nonempty :=
  Finset.card_pos.mp (retained_pos (G.history_nonzero T d x.property.2.1))

def Local (x : Small G T d p) (y : Spacetime.Col X (p+1+1) M) :=
  ∃ (B : Box D L) (W : Window m),
    (∀ j, (B j).width = 2 * (supp x).card + 2) ∧ blockCount W ≤ 2 * (supp x).card + 2 ∧
    Supported (G.zone T d B W (p+1)) x.val ∧ Supported (G.zone T d B W (p+1+1)) y ∧
    (product X M).boundary (p+1) y = x.val

theorem local_exists (hp : 1 < p+1+1) (x : Small G T d p) :
    ∃ y, Local x y := by
  let a : G.BlockPolymer T d p := ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩
  obtain ⟨B,W,y,he⟩ := G.small_filling T d a x.property.2.2.2 (by omega) (.inl hp)
  exact ⟨y,B,W,he⟩

def filling (hp : 1 < p+1+1) (x : Small G T d p) := (local_exists hp x).choose

theorem filling_local (hp : 1 < p+1+1) (x : Small G T d p) : Local x (filling hp x) :=
  (local_exists hp x).choose_spec

theorem filling_boundary (hp : 1 < p+1+1) (x : Small G T d p) :
    (product X M).boundary (p+1) (filling hp x) = x.val := by
  obtain ⟨_,_,_,_,_,_,he⟩ := filling_local hp x
  exact he

theorem filling_hit {Y : Cellular (ZMod N)} {H : Grid Y D L} {e : Bool} {q : ℤ}
    (hp : 1 < p+1+1) (x : Small G T d p) {y : Spacetime.Col Y (q+1) M}
    {i : Spacetime.Cell Y (q+1) M} {j : Spacetime.Cell X (p+1+1) M}
    (hi : y i ≠ 0) (hj : filling hp x j ≠ 0)
    (hc : Paired (H.address T e i) (G.address T d j)) :
    Reaches (roots H T e y) (supp x) := by
  obtain ⟨B,W,hw,hb,hx,hy,_⟩ := filling_local hp x
  exact hit_reaches H T e G d hw hb hx x.property.2.1 hi (hy j hj) hc

end
end PolymerGas.Activity
