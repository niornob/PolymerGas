import PolymerGas.Activity.Window
import PolymerGas.Activity.Candidates
import PolymerGas.Activity.Crossing

/-! Charge a contact or a hit on a filling to retained sites. The time
coordinate is unchanged on passing to a covering horizontal site. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L]
    {X Y : Cellular (ZMod N)} {p q : ℤ}

def Reaches (U : Finset (Site D L p m)) (V : Finset (Site D L q m)) :=
  ∃ b ∈ V, b ∈ candidates q V.card U

def roots (G : Grid X D L) (T : TimeBlocks M m) (d : Bool) (x : Spacetime.Col X p M) :=
  sites (retained (G.history T d x))

variable (G : Grid X D L) (T : TimeBlocks M m) (d : Bool)

theorem root_cover {x : Spacetime.Col X p M} {i} (hi : x i ≠ 0) :
    ∃ a ∈ roots G T d x, Covers (G.address T d i) a := by
  obtain ⟨a,ha,hc⟩ := retained_cover ((G.history_ne T d x _).mpr ⟨i,hi,rfl⟩)
  exact ⟨a,(mem_sites _).mpr ha,hc⟩

theorem touch_reaches {x y : Spacetime.Col X p M} (h : ¬ (G.fineContact T d p).Apart x y) :
    Reaches (roots G T d x) (roots G T d y) := by
  unfold Gas.Contact.Apart at h
  push Not at h
  obtain ⟨i,j,hi,hj,hij⟩ := h
  obtain ⟨a,ha,hia⟩ := root_cover G T d (x := x) (i := i) hi
  obtain ⟨b,hb,hjb⟩ := root_cover G T d (x := y) (i := j) hj
  exact ⟨b,hb,candidate ha ((contact_close (hia.contact hjb hij)).mono (by omega))⟩

variable (H : Grid Y D L) (e : Bool)

/-- No closure or size restriction on the test chain x. -/
theorem hit_reaches {x : Spacetime.Col X p M} {y : Spacetime.Col Y q M}
    {B : Box D L} {W : Window m}
    (hw : ∀ j, (B j).width = 2 * (roots H T e y).card + 2)
    (hb : blockCount W ≤ 2 * (roots H T e y).card + 2)
    (hy : Supported (H.zone T e B W q) y) (hn : y ≠ 0)
    {i : Spacetime.Cell X p M} {j : Spacetime.Cell Y (q+1) M}
    (hi : x i ≠ 0) (hj : H.zone T e B W (q+1) j)
    (hp : Paired (G.address T d i) (H.address T e j)) :
    Reaches (roots G T d x) (roots H T e y) := by
  obtain ⟨a,ha,hia⟩ := root_cover G T d (x := x) (i := i) hi
  obtain ⟨b,hb'⟩ := Finset.card_pos.mp (retained_pos (H.history_nonzero T e hn))
  obtain ⟨k,hk,hkb⟩ := (H.history_ne T e y b).mp (retained_ne.mp ((mem_sites b).mp hb')).1
  obtain ⟨ht,hs⟩ := zone_span T e H hw hb hj (hy k hk)
  refine ⟨b,hb',candidate ha ?_⟩
  rw [← hkb]
  constructor
  · rw [← hia.1,hp.1]
    exact ht.mono (by omega)
  · intro l
    exact (((cover_close hia).symm.2 l).trans (hp.2 l) |>.trans (hs l)).mono (by omega)

end
end PolymerGas.Activity
