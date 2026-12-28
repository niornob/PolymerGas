import PolymerGas.Gas.Components

/-! A local test on a clique reads either the complete row or the zero row on each component. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {I R : Type} [Zero R] (G : Contact I)

def CliqueOn (S : I → Prop) := ∀ i j, S i → S j → G.meet i j

theorem piece_on {S : I → Prop} (h : CliqueOn G S) (x : I → R) (r : I) :
    (∀ i, S i → G.piece x r i = x i) ∨ ∀ i, S i → G.piece x r i = 0 := by
  by_cases he : ∃ i, S i ∧ G.piece x r i ≠ 0
  · obtain ⟨i,hi,hu⟩ := he
    obtain ⟨hr,hx⟩ := Contact.piece_ne.mp hu
    left
    intro j hj
    by_cases hz : x j = 0
    · simp [Contact.piece,hz]
    · exact if_pos (hr.tail ⟨hx,hz,h i j hi hj⟩)
  · right
    push Not at he
    exact he

theorem piece_test {S : I → Prop} (h : CliqueOn G S) (P : (I → R) → Prop)
    (localP : ∀ x y, (∀ i, S i → x i = y i) → P y → P x)
    (zeroP : P 0) {x : I → R} (hx : P x) (r : I) : P (G.piece x r) := by
  rcases piece_on G h x r with he | he
  · exact localP _ x he hx
  · exact localP _ 0 he zeroP

end
end PolymerGas.Point
