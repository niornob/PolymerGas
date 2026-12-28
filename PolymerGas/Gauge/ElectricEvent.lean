import PolymerGas.Gauge.GridPair
import PolymerGas.Gauge.Reorient
import PolymerGas.Cubical.Closure

/-! The electric winding event uses the primal closures and primal boundary. -/
namespace PolymerGas.Gauge
open Duality Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L] [NeZero N] (s : ℕ) (hd : d = 2*(s+2))
local notation "R" => ZMod N
local notation "X" => torus R d L
local notation "Y" => dualGrid R d L
local notation "P" => electricPair N d L s hd

def electricWinds (a : (X).Col (↑(s+2 : ℕ))) : Prop :=
  ∃ i, (contact d L (s+1+1)).piece a i ∉ LinearMap.range ((X).boundary (s+1+1))

def electricEvent (hd : d = 2*(s+2)) (b : (Y).Col (s+1+1)) :=
  electricWinds (N := N) (d := d) (L := L) s (b ∘ (electricPair N d L s hd).lower)

theorem electric_piece (a : (X).Col (s+1+1)) (ha : a ∈ LinearMap.range ((X).boundary (s+1+1)))
    (hw : electricWinds (N := N) (d := d) (L := L) s a) :
    winding (Y) s (signedLabel s hd a) := by
  obtain ⟨i,hi⟩ := hw
  have hc : (X).boundary (s+1) a = 0 := by
    obtain ⟨v,rfl⟩ := ha
    exact (X).boundary_boundary _ _
  let c := (contact d L (s+1+1)).piece a i
  have hz : (X).boundary (s+1) c = 0 :=
    Gas.Contact.piece_cycle (localRows R d L (s+1)) ⟨a,hc⟩ i
  refine ⟨signedLabel s hd c, signed_closed s hd c hz, ?_, mt (signed_exact s hd c).mp hi⟩
  intro u hu
  change a ((P).lower.symm u) = 0 at hu
  change c ((P).lower.symm u) = 0
  unfold c Gas.Contact.piece
  split
  · exact hu
  · rfl

theorem electric_witness (φ : (Y).Col (s+1)) (hw : electricEvent s hd ((Y).d (s+1) φ)) :
    winding (Y) s ((Y).d (s+1) φ) := by
  let a := (Y).d (s+1) φ ∘ (P).lower
  have he : signedLabel s hd a = (Y).d (s+1) φ := by
    funext j
    simp [signedLabel, a]
  have ha := (signed_exact s hd a).mp (by rw [he]; exact LinearMap.mem_range_self _ φ)
  rw [← he]
  exact electric_piece s hd a ha hw

variable (β j : ℝ)
def electricProb (N d L : ℕ) [NeZero N] [NeZero L] (s : ℕ) (hd : d = 2*(s+2)) (β j : ℝ) :=
  event (defectLaw (dualGrid (ZMod N) d L) s (fun _ => j) β) (electricEvent s hd)

theorem electric_bound (ht : 0 ≤ β*j) :
    0 ≤ electricProb N d L s hd β j ∧
    electricProb N d L s hd β j ≤ 1 - ontoProb (β*j) (X) s := by
  rw [electricProb, uniform_defects]
  exact grid_bound s _ ht _ (electric_witness s hd)

theorem electric_reading (K : (X).cell (↑(s+2 : ℕ)+1+1) → ℝ) :
    (electricProb N d L s hd β j : ℂ) =
      ∑ a, if electricWinds (N := N) (d := d) (L := L) s a then
        reading β (H (X) (s+2) (fun _ => j) K) (electricOutcome (X) (s+2) a) else 0 := by
  rw [electricProb, event, Complex.ofReal_sum]
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr (P).lower (Equiv.refl R))
  intro a
  have he : electricEvent s hd (signedLabel s hd a) =
      electricWinds (N := N) (d := d) (L := L) s a := by
    simp [electricEvent, signedLabel, Function.comp_def]
  rw [electric_defects (X) (s+2) (fun _ => j) K β (P)]
  change (if _ then _ else _) = Complex.ofReal (if electricEvent s hd (signedLabel s hd a)
    then defectLaw (Y) s (fun _ => j) β (signedLabel s hd a) else 0)
  simp only [he, apply_ite Complex.ofReal, Complex.ofReal_zero]
  rfl

end
end PolymerGas.Gauge
