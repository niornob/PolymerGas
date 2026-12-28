import PolymerGas.Cubical.ShortPath
import PolymerGas.Cubical.Centered
import PolymerGas.Cubical.Neighbor
import PolymerGas.Cubical.Box

/-! Localize a connected family using any occupied root. The edge condition
at every base leaves space for every active direction of the cell. -/
namespace PolymerGas.Cubical

variable {I R : Type} [Fintype I] [Zero R] {G : Gas.Contact I} {x : I → R}
    {d L n : ℕ}

def around (a : Vertex d L) (n : ℕ) (h : 2*n+2 < L) : Box d L :=
  fun j => centered (a j) n h

theorem around_width (a : Vertex d L) (n : ℕ) (h : 2*n+2 < L) (i : Fin d) :
    (around a n h i).width = 2*n+2 := rfl

theorem lift_reach {a b : I} (f : I → ZMod L)
    (hf : ∀ i j, G.meet i j → Nearby (f i) (f j))
    (ha : x a ≠ 0) (h : G.Reach x a b) (hn : (sites x).card ≤ n) :
    ∃ t : ℤ, -(n : ℤ) < t ∧ t < n ∧ f b = f a + (t : ZMod L) := by
  obtain ⟨k,hk,hp⟩ := short_path ha h
  obtain ⟨t,hl,hu,he⟩ := lift_steps f (fun i j e => hf i j e.2.2) hp
  exact ⟨t, by omega, by omega, he⟩

theorem localize [NeZero L] (C : I → Cube d L)
    (step : ∀ i j, G.meet i j → ∀ k, Nearby ((C i).1 k) ((C j).1 k))
    (hc : G.Connected x) {a : I} (ha : x a ≠ 0) (hn : (sites x).card ≤ n)
    (hL : 2*n+2 < L) {b : I} (hb : x b ≠ 0) :
    Inside (around (C a).1 n hL) (C b) := by
  intro k
  obtain ⟨t,hl,hu,he⟩ := lift_reach (fun i => (C i).1 k)
    (fun i j e => step i j e k) ha (hc a b ha hb) hn
  have hedge : (around (C a).1 n hL k).edge ((C b).1 k) := by
    rw [he]
    exact centered_edge _ _ _ t hl.le hu.le
  split
  · exact hedge
  · exact ((around (C a).1 n hL k).endpoints hedge).1

theorem small_width {n L : ℕ} (hn : 0 < n) (h : 8*n < L) : 2*n+2 < L := by omega

end PolymerGas.Cubical
