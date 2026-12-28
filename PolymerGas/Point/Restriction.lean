import PolymerGas.Point.Marks

/-! Each local equation survives restriction to one component with zero exterior data. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N))

theorem legal_zero : Legal X 0 := by
  refine ⟨mark_zero X, ?_, ?_, ?_⟩
  · exact (map_zero (X.d 0)).symm
  · exact map_zero (X.boundary 0)
  · exact map_zero (X.d ((0:ℤ)+1+1))

theorem piece_legal {G : Contact (Site X)} (hG : LocalGraph X G)
    {x : Field X} (hx : Legal X x) (r : Site X) : Legal X (G.piece x r) := by
  constructor
  · intro i
    unfold Contact.piece
    split
    · exact hx.shape i
    · exact mark_zero X i
  · funext b
    refine piece_test G (hG.shift b) (fun y => (powersOf X y).1 b = X.d 0 (labels X y) b)
      ?_ (congrFun (legal_zero X).shift b) (congrFun hx.shift b) r
    intro y z he hz
    refine Eq.trans (congrArg (fun m : Mark N => m.2.1) (he (.inr (.inl b)) rfl))
      (hz.trans ?_)
    rw [Cellular.d_apply,Cellular.d_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : X.bd 0 a b = 0
    · rw [h,zero_mul,zero_mul]
    · rw [labels,labels,he (.inl a) h]
  · funext a
    refine piece_test G (hG.boundary a) (fun y => X.boundary 0 (powersOf X y).2 a = 0)
      ?_ (congrFun (legal_zero X).boundary a) (congrFun hx.boundary a) r
    intro y z he hz
    refine Eq.trans ?_ hz
    rw [Cellular.boundary_apply,Cellular.boundary_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : X.bd 0 a b = 0
    · rw [h,zero_mul,zero_mul]
    · simp only [powersOf,he (.inr (.inl b)) h]
  · funext d
    refine piece_test G (hG.closed d) (fun y => X.d ((0:ℤ)+1+1) (flux X y) d = 0)
      ?_ (congrFun (legal_zero X).closed d) (congrFun hx.closed d) r
    intro y z he hz
    refine Eq.trans ?_ hz
    rw [Cellular.d_apply,Cellular.d_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : X.bd ((0:ℤ)+1+1) c d = 0
    · rw [h,zero_mul,zero_mul]
    · rw [flux,flux,he (.inr (.inr c)) h]

end
end PolymerGas.Point
