import PolymerGas.Cubical.Labels
import PolymerGas.Duality.Normalization

namespace PolymerGas.Activity
open Cubical

noncomputable def spatialEquiv (N d L : ℕ) [NeZero N] [NeZero L] (p : ℤ) :
    LinearMap.ker ((torus (ZMod N) d L).d (p + 1)) ≃
      ((Directions d (p + 1) → ZMod N) × LinearMap.range ((torus (ZMod N) d L).d p)) where
  toFun w :=
    (readout w.1,
      ⟨w.1 - representative L (readout w.1), by
        obtain ⟨g, hg⟩ := flat_rep w.1 w.2
        refine ⟨g, ?_⟩
        exact (sub_eq_iff_eq_add.mpr (hg.trans (add_comm _ _))).symm⟩)
  invFun x :=
    ⟨representative L x.1 + x.2.1, by
      obtain ⟨g, hg⟩ := x.2.2
      rw [← hg]
      simp [map_add, representative_closed, Cellular.d_d]⟩
  left_inv w := by
    apply Subtype.ext
    simp only
    abel_nf
  right_inv x := by
    apply Prod.ext
    · obtain ⟨g, hg⟩ := x.2.2
      ext S
      have hr : readout (representative L x.1 + ((torus (ZMod N) d L).d p) g) = x.1 := by
        rw [readout_add, readout_representative]
      rw [hg] at hr
      exact congrFun hr S
    · apply Subtype.ext
      change representative L x.1 + x.2.1 - representative L
        (readout (representative L x.1 + x.2.1)) = x.2.1
      rw [show readout (representative L x.1 + x.2.1) = x.1 by
        obtain ⟨g, hg⟩ := x.2.2
        rw [← hg]
        rw [readout_add, readout_representative]]
      abel

theorem spatial_count (N d L : ℕ) [NeZero N] [NeZero L] (p : ℤ) :
    Nat.card (LinearMap.ker ((torus (ZMod N) d L).d (p+1))) =
      Nat.card (Directions d (p+1) → ZMod N) * Nat.card (LinearMap.range ((torus (ZMod N) d L).d p)) := by
  rw [Nat.card_congr (spatialEquiv N d L p)]
  rw [Nat.card_prod]

end PolymerGas.Activity
