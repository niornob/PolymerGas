import PolymerGas.Gas.Contact

namespace PolymerGas.Thermal

open PolymerGas.Gas

theorem isolated_piece {I R : Type} [AddCommGroup R] {G : Contact I}
    {x y z : I → R} {i : I} (hc : G.Connected y) (hi : y i ≠ 0)
    (ha : G.Apart y z)
    (he : ∀ j k, y j ≠ 0 → G.meet j k → x k = y k - z k) :
    G.piece x i = y := by
  apply Contact.piece_unique hc hi
  · intro j hj
    have hz : z j = 0 := by
      by_contra hn
      exact ha j j hj hn (G.self j)
    rw [he j j hj (G.self j), hz, sub_zero]
  · intro j k hj hk hmeet
    have hzk : z k = 0 := by
      by_contra hn
      exact ha j k hj hn hmeet
    rw [he j k hj hmeet, hzk, sub_zero] at hk
    exact hk

end PolymerGas.Thermal
