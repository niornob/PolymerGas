import PolymerGas.Pressure.SourceSlice
import PolymerGas.Pressure.UnitCell
import PolymerGas.Pressure.RealBranch
import PolymerGas.Pressure.ClosedTrace

namespace PolymerGas.Pressure
open Filter Topology Metric Quantum Cubical
open scoped Classical
noncomputable section

variable {N d p q : ℕ} [NeZero N] [NeZero q]
variable (J : Cell d q p → ℝ) (K : Cell d q ((p : ℤ)+1+1) → ℝ)

abbrev CellSources (N d p L : ℕ) := Sources N (Cell d L ((p:ℤ)+1))

def cellData (x : CellSources N d p q) (hx : reflect x = x) :
    HermitianData (torus (ZMod N) d q) p where
  J a := J a
  K c := K c
  g := shiftSource x
  f := clockSource x
  realJ _ := Complex.conj_ofReal _
  realK _ := Complex.conj_ofReal _
  shift i j := (hermitian_modes hx i j).1
  clock i j := (hermitian_modes hx i j).2

theorem cell_bound {C R : ℝ} (hj : ∀ a, |J a| ≤ C) (hk : ∀ c, |K c| ≤ C)
    (x : CellSources N d p q) (hx : reflect x = x) (hr : ‖x‖ ≤ R) :
    DataBound (cellData J K x hx) C R := by
  refine ⟨fun a => ?_,fun c => ?_,fun b => ?_⟩
  · simpa [cellData] using hj a
  · simpa [cellData] using hk c
  exact (full_modes x b).le.trans ((norm_le_pi_norm x b).trans hr)

def cellTrace (β : ℝ) (i : ℕ) [NeZero i] (M : ℕ) (x : CellSources N d p q) :=
  trotterFamily (torus (ZMod N) d (q*i)) p β (fun a => J (periodCell q a))
    (fun c => K (periodCell q c)) M (pullSources (periodCell q) x)

theorem cell_trace (β : ℝ) (i : ℕ) [NeZero i] (M : ℕ)
    (x : CellSources N d p q) (hx : reflect x = x) :
    cellTrace J K β i M x = perturbedTrace (periodicData (cellData J K x hx) i) β M := rfl

theorem cell_branch {r i M : ℕ} [NeZero i] [NeZero M] (hd : p+1+(r+1) = d)
    {β C R : ℝ} (hb : 0 ≤ β) {P : CellSources N d p q → ℂ}
    (h : MeshBound (closedBall 0 R) 0 ((↑(q*i) : ℝ)^d) C (cellTrace J K β i M) P)
    (x : CellSources N d p q) (hx : reflect x = x) (hr : x ∈ closedBall 0 R) :
    P x = ↑(spatialPressure (periodicData (cellData J K x hx)) β i M) := by
  have ht := h.real_log (fun _ hy => hy.1) (slice_connected R)
    ⟨mem_closedBall_self (nonempty_closedBall.mp ⟨x,hr⟩),reflect_zero⟩
    (pow_pos (by exact_mod_cast NeZero.pos (q*i)) _) (fun y hy => positive_transfer
      (periodicData (cellData J K y hy.2) i) (Point.gridPair N d (q*i) p r hd) hb M)
  rw [spatialPressure,dif_neg (NeZero.ne i)]
  exact ht x ⟨hr,hx⟩

end
end PolymerGas.Pressure
