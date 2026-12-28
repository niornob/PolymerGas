import PolymerGas.Cubical.BlockSite
import PolymerGas.Cubical.Localization

/-! A consecutive run of blocks is described by its edge bases. The
terminal vertex of the corresponding time interval adds no extra block. -/
namespace PolymerGas.Cubical
noncomputable section

abbrev Window (m : ℕ) := Option (Segment m)

def usesBlock {m : ℕ} (W : Window m) (i : ZMod m) : Prop :=
  match W with
  | none => True
  | some I => I.edge i

def blockCount {m : ℕ} (W : Window m) : ℕ :=
  match W with
  | none => m
  | some I => I.width

variable {d L m n : ℕ} [NeZero L] [NeZero m] {p : ℤ} {R : Type} [Zero R]
    {x : Site d L p m → R}

def retainedSize (x : Site d L p m → R) : ℕ := (sites (retained x)).card

theorem retained_pos (hx : x ≠ 0) : 0 < retainedSize x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj,_⟩ := retained_cover (x := x) (i := i) hi
  exact Finset.card_pos.mpr ⟨j,(mem_sites _).mpr hj⟩

theorem locate_blocks (hc : (blockContact d L p m).Connected x) (hx : x ≠ 0)
    (hn : retainedSize x ≤ n) (hL : 2*n+2 < L) :
    ∃ (B : Box d L) (W : Window m), (∀ j, (B j).width = 2*n+2) ∧
      blockCount W ≤ 2*n+2 ∧ ∀ i, x i ≠ 0 → Inside B (space i) ∧ usesBlock W (block i) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (retained_pos hx)
  have ha' := (mem_sites a).mp ha
  have hr := retained_connected hc
  let B := around (space a).1 n hL
  have hb (i) (hi : retained x i ≠ 0) : Inside B (space i) := by
    refine localize space ?_ hr ha' hn hL hi
    rintro u v ⟨_,c,hu,hv⟩ j
    exact face_step hu hv j
  have hw : ∃ W : Window m, blockCount W ≤ 2*n+2 ∧
      ∀ i, retained x i ≠ 0 → usesBlock W (block i) := by
    by_cases hm : 2*n+2 < m
    · refine ⟨some (centered (block a) n hm),le_rfl,?_⟩
      intro i hi
      obtain ⟨t,hl,hu,he⟩ := lift_reach (G := blockContact d L p m) block (fun _ _ h => h.1) ha' (hr a i ha' hi) hn
      rw [he]
      exact centered_edge _ _ _ t hl.le hu.le
    · exact ⟨none,le_of_not_gt hm,fun _ _ => trivial⟩
  obtain ⟨W,hw,ht⟩ := hw
  refine ⟨B,W,fun _ => rfl,hw,?_⟩
  intro i hi
  obtain ⟨j,hj,hij⟩ := retained_cover hi
  exact ⟨(hb j hj).faces hij.2, hij.1.symm ▸ ht j hj⟩

theorem small_blocks (hc : (blockContact d L p m).Connected x) (hx : x ≠ 0)
    (hs : 8 * retainedSize x < L) :
    ∃ (B : Box d L) (W : Window m), (∀ j, (B j).width = 2 * retainedSize x + 2) ∧
      blockCount W ≤ 2 * retainedSize x + 2 ∧
      ∀ i, x i ≠ 0 → Inside B (space i) ∧ usesBlock W (block i) :=
  locate_blocks hc hx le_rfl (small_width (retained_pos hx) hs)

end
end PolymerGas.Cubical
