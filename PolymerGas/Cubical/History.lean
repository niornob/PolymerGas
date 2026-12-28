import PolymerGas.Cubical.Grid
import PolymerGas.Cubical.FineTime

/-! Block histories record every fine coefficient separately. In particular
labels in the same block cannot cancel in the occupancy test. -/
namespace PolymerGas.Cubical.Grid
open Spacetime
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} {d L M m : ℕ} [NeZero M] [NeZero m]
    (G : Grid X d L) (T : TimeBlocks M m) (incoming : Bool) {q : ℤ}

def address : Spacetime.Cell X q M → Site d L q m
  | .inl (i,b) => .inl (T.owner i,G.coord _ b)
  | .inr (i,a) => .inr (T.owner (slabIndex incoming i),G.coord _ a)

def history (z : Spacetime.Col X q M) (s : Site d L q m) : Spacetime.Col X q M :=
  fun c => if G.address T incoming c = s then z c else 0

omit [NeZero m] in
theorem history_ne (z : Spacetime.Col X q M) (s : Site d L q m) :
    G.history T incoming z s ≠ 0 ↔
      ∃ c, z c ≠ 0 ∧ G.address T incoming c = s := by
  constructor
  · intro hn
    obtain ⟨c,hc⟩ := Function.ne_iff.mp hn
    change (if G.address T incoming c = s then z c else 0) ≠ 0 at hc
    split at hc
    · next he => exact ⟨c,hc,he⟩
    exact (hc rfl).elim
  · rintro ⟨c,hc,rfl⟩ he
    exact hc (by simpa [history] using congrFun he c)

omit [NeZero m] in
theorem history_nonzero {z : Spacetime.Col X q M} (hz : z ≠ 0) :
    G.history T incoming z ≠ 0 := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hz
  exact Function.ne_iff.mpr ⟨_,(G.history_ne T incoming z _).mpr ⟨c,hc,rfl⟩⟩

def zone (B : Box d L) (W : Window m) (q : ℤ) : Spacetime.Cell X q M → Prop :=
  match W with
  | none => whole X (G.region B) q M
  | some I => strip X (G.region B) q (T.fine incoming I)

theorem zone_of_site (B : Box d L) (W : Window m) (c : Spacetime.Cell X q M)
    (hs : Inside B (space (G.address T incoming c)))
    (ht : usesBlock W (block (G.address T incoming c))) :
    G.zone T incoming B W q c := by
  rcases c with ⟨i,b⟩ | ⟨i,a⟩
  · cases W with
    | none => exact ⟨trivial,hs⟩
    | some I => exact ⟨T.fine_vertex incoming I i ht,hs⟩
  · cases W with
    | none => exact ⟨trivial,hs⟩
    | some I => exact ⟨(T.fine_edge incoming I i).mpr ht,hs⟩

def size [NeZero L] (z : Spacetime.Col X q M) := retainedSize (G.history T incoming z)

theorem small_zone [NeZero L] {z : Spacetime.Col X q M} (hz : z ≠ 0)
    (hc : (blockContact d L q m).Connected (G.history T incoming z))
    (hs : 8 * G.size T incoming z < L) :
    ∃ (B : Box d L) (W : Window m), (∀ j, (B j).width = 2 * G.size T incoming z + 2) ∧
      blockCount W ≤ 2 * G.size T incoming z + 2 ∧ Supported (G.zone T incoming B W q) z := by
  obtain ⟨B,W,hw,ht,h⟩ := small_blocks hc (G.history_nonzero T incoming hz) hs
  refine ⟨B,W,hw,ht,?_⟩
  intro c hne
  obtain ⟨ha,hb⟩ := h _ ((G.history_ne T incoming z _).mpr ⟨c,hne,rfl⟩)
  exact G.zone_of_site T incoming B W c ha hb

end
end PolymerGas.Cubical.Grid
