import PolymerGas.Activity.Endpoint
import PolymerGas.Activity.Span
import PolymerGas.Cubical.BlockRows

/-! A filling may use terminal vertices outside the last occupied
block. In the incoming convention it may also start one slice earlier. -/

namespace PolymerGas.Activity
open Cubical
noncomputable section

variable {M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L]
    (T : TimeBlocks M m) (d : Bool)

theorem owner_vertex (I : Segment m) (i : ZMod M) (hi : (T.expand I).vertex i) :
    I.vertex (T.owner i) := by
  rcases vertex_or_end (T.expand I) i hi with he|he
  · exact (I.endpoints ((T.expand_edge I i).mp he)).1
  rw [he]
  have hend : (T.expand I).start + ((T.expand I).width : ZMod M) =
      T.start (I.start + I.width) := offset_end _ _
  rw [hend,T.owner_start,Segment.vertex,offset_cast _ _ I.short]

def InWindow (I : Segment m) (x : ZMod m) :=
  ∃ k : ℤ, -1 ≤ k ∧ k ≤ I.width ∧ x = I.start + k

theorem window_vertex {I : Segment m} {x : ZMod m} (h : I.vertex x) :
    InWindow I x := by
  unfold Segment.vertex at h
  exact ⟨(x-I.start).val,by omega,by omega,by simp⟩

theorem window_fine (I : Segment m) (i : ZMod M) (hi : (T.fine d I).vertex i) :
    InWindow I (T.owner i) := by
  cases d
  · exact window_vertex (owner_vertex T I i hi)
  · have hh : (T.expand I).vertex (i+1) := by
      change (i - ((T.expand I).start - 1)).val ≤ (T.expand I).width at hi
      rw [show i - ((T.expand I).start - 1) = i+1 - (T.expand I).start by abel] at hi
      exact hi
    have hv := owner_vertex T I _ hh
    rcases T.owner_next i with he|he
    · rw [he] at hv
      exact window_vertex hv
    · rw [he] at hv
      have hk : (T.owner i + 1 - I.start).val ≤ I.width := hv
      refine ⟨((T.owner i + 1 - I.start).val : ℤ)-1,by omega,by omega,?_⟩
      rw [Int.cast_sub,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val]
      abel

variable {R : Type} [CommRing R] {X : Cellular R} (G : Grid X D L)
    {p q : ℤ} {B : Box D L} {W : Window m}

omit [NeZero L] in
theorem zone_address {x : Spacetime.Cell X p M} (h : G.zone T d B W p x) :
    Inside B (space (G.address T d x)) ∧
      ∀ I, W = some I → InWindow I (block (G.address T d x)) := by
  rcases x with ⟨i,c⟩|⟨i,c⟩ <;> cases W with
  | none => exact ⟨h.2, by simp⟩
  | some I =>
    refine ⟨h.2,?_⟩
    rintro J he
    cases he
    first
    | exact window_fine T d I i h.1
    | exact window_vertex (I.endpoints ((T.fine_edge d I i).mp h.1)).1

theorem zone_span {x : Spacetime.Cell X p M} {y : Spacetime.Cell X q M} {n : ℕ}
    (hw : ∀ j, (B j).width = 2*n+2) (hb : blockCount W ≤ 2*n+2)
    (hx : G.zone T d B W p x) (hy : G.zone T d B W q y) :
    Span (2*n+3) (block (G.address T d x)) (block (G.address T d y)) ∧
    ∀ j, Span (2*n+2) ((space (G.address T d x)).1 j) ((space (G.address T d y)).1 j) := by
  obtain ⟨ha,hx'⟩ := zone_address T d G hx
  obtain ⟨hc,hy'⟩ := zone_address T d G hy
  refine ⟨?_,fun j => (span_box ha hc j).mono (hw j).le⟩
  cases W with
  | none =>
    change m ≤ 2*n+2 at hb
    let a := block (G.address T d x)
    let b := block (G.address T d y)
    have := (b-a).val_lt
    exact ⟨(b-a).val,by omega,by omega,by simp [a,b]⟩
  | some I =>
    change I.width ≤ 2*n+2 at hb
    obtain ⟨i,hi,hu,he⟩ := hx' I rfl
    obtain ⟨k,hk,hv,hf⟩ := hy' I rfl
    exact span_offsets he hf (by omega) (by omega)

end
end PolymerGas.Activity
