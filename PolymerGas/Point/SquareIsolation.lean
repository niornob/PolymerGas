import PolymerGas.Point.SquareReduction

/-! A nonzero local gradient in one profile forces the other profile to vanish on the same row. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {b : Link 2 L}

theorem isolate_vertex (h : SquareApart x y) (hd : (torus (ZMod N) 2 L).d 0 x.vertex b ≠ 0) :
    b ∉ y.links ∧ (torus (ZMod N) 2 L).d 0 y.vertex b = 0 := by
  obtain ⟨a,ha,hn⟩ : ∃ a : Vtx 2 L, IsFace a.val b.val ∧ x.vertex a ≠ 0 := by
    by_contra he
    push Not at he
    apply hd
    rw [Cellular.d_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hz : (torus (ZMod N) 2 L).bd 0 a b = 0
    · rw [hz,zero_mul]
    · rw [he a (entry_face (R := ZMod N) hz),mul_zero]
  have hi := h (.inl a) ((mem_footprint x _).mpr hn)
  refine ⟨fun hb => hi (.inr (.inl b)) ((mem_footprint y _).mpr hb) (.inl (endpoint_meet ha)),?_⟩
  rw [Cellular.d_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hz : (torus (ZMod N) 2 L).bd 0 w b = 0
  · rw [hz,zero_mul]
  have hw : y.vertex w = 0 := by
    by_contra hw
    exact hi (.inl w) ((mem_footprint y _).mpr hw)
      (.inl ⟨.inl (.inr (.inl b)),ha,entry_face (R := ZMod N) hz⟩)
  rw [hw,mul_zero]

theorem isolate_face (h : SquareApart x y) (hd : (torus (ZMod N) 2 L).boundary (0+1) x.tile b ≠ 0) :
    b ∉ y.links ∧ (torus (ZMod N) 2 L).boundary (0+1) y.tile b = 0 := by
  obtain ⟨c,hc,hn⟩ : ∃ c : Tile 2 L, IsFace b.val c.val ∧ x.tile c ≠ 0 := by
    by_contra he
    push Not at he
    apply hd
    rw [Cellular.boundary_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hz : (torus (ZMod N) 2 L).bd (0+1) b c = 0
    · rw [hz,zero_mul]
    · rw [he c (entry_face (R := ZMod N) hz),mul_zero]
  have hi := h (.inr (.inr c)) ((mem_footprint x _).mpr hn)
  refine ⟨fun hb => hi (.inr (.inl b)) ((mem_footprint y _).mpr hb) (tile_endpoint hc),?_⟩
  rw [Cellular.boundary_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hz : (torus (ZMod N) 2 L).bd (0+1) b d = 0
  · rw [hz,zero_mul]
  have hw : y.tile d = 0 := by
    by_contra hw
    exact hi (.inr (.inr d)) ((mem_footprint y _).mpr hw)
      (.inr ⟨c,d,b,rfl,rfl,hc,entry_face (R := ZMod N) hz⟩)
  rw [hw,mul_zero]

theorem propagate_left (h : SquareApart x y) (hp : Propagates (squareAdd x y)) :
    Propagates x := by
  rw [square_add_data] at hp
  intro b hb
  constructor
  · by_contra hn
    obtain ⟨hy,hz⟩ := isolate_vertex h hn
    have hu := (hp b (by simp [hb,hy])).1
    change (torus (ZMod N) 2 L).d 0 (x.vertex + y.vertex) b = 0 at hu
    rw [map_add,Pi.add_apply,hz,add_zero] at hu
    exact hn hu
  · by_contra hn
    obtain ⟨hy,hz⟩ := isolate_face h hn
    have hu := (hp b (by simp [hb,hy])).2
    change (torus (ZMod N) 2 L).boundary (0+1) (x.tile + y.tile) b = 0 at hu
    rw [map_add,Pi.add_apply,hz,add_zero] at hu
    exact hn hu

theorem propagate_add (h : SquareApart x y) :
    Propagates (squareAdd x y) ↔ Propagates x ∧ Propagates y := by
  constructor
  · intro hp
    refine ⟨propagate_left h hp,propagate_left (square_apart_symm h) ?_⟩
    rwa [squareAdd,add_comm]
  · rintro ⟨hx,hy⟩
    rw [square_add_data]
    intro b hb
    simp only [Finset.mem_union,not_or] at hb
    simp only [map_add,Pi.add_apply,(hx b hb.1).1,(hx b hb.1).2,(hy b hb.2).1,(hy b hb.2).2,
      add_zero,and_self]

end
end PolymerGas.Point
