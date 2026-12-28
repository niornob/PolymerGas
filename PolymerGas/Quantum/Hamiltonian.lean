import PolymerGas.Quantum.Projectors

/-! The two parts of the Hamiltonian have the same form in different bases. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

/-- Character polynomial of the local source, including its constant mode. -/
def modes (g : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  ∑ n, g n * stdAddChar (n * j)

def delta (x : ZMod N) : ℂ := if x = 0 then 1 else 0

def hamiltonian (U : A → Matrix I I ℂ) (L : B → Matrix I I ℂ)
    (J : A → ℂ) (g : B → ZMod N → ℂ) : Matrix I I ℂ :=
  -(∑ a, J a • average N (U a)) - ∑ b, ∑ n : ZMod N, g b n • (L b ^ n.val)

/-- The eigenvalue of minus the Hamiltonian, with complex sources allowed. -/
def score (J : A → ℂ) (g : B → ZMod N → ℂ) (x : A → ZMod N) (j : B → ZMod N) : ℂ :=
  (∑ a, J a * delta (x a)) + ∑ b, modes (g b) (j b)

theorem hamiltonian_eigen (U : A → Matrix I I ℂ) (L : B → Matrix I I ℂ)
    (J : A → ℂ) (g : B → ZMod N → ℂ) (x : A → ZMod N) (j : B → ZMod N) (v : I → ℂ)
    (hu : ∀ a, average N (U a) *ᵥ v = delta (x a) • v)
    (hl : ∀ b, L b *ᵥ v = stdAddChar (j b) • v) :
    hamiltonian U L J g *ᵥ v = (-score J g x j) • v := by
  have hp (b : B) (n : ZMod N) :
      L b ^ n.val *ᵥ v = stdAddChar (n * j b) • v := by
    rw [pow_eigen _ _ _ (hl b), ← map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]
  rw [hamiltonian, sub_mulVec, neg_mulVec, score, neg_smul, add_smul, neg_add]
  simp only [sum_mulVec, smul_mulVec, hp, hu, smul_smul, modes, Finset.sum_smul, sub_eq_add_neg]

open scoped Classical

variable (X : Cellular (ZMod N)) (p : ℕ)

/-- Equation Hx. The shift at a single cell adds its coordinate unit. -/
def Hx (J : X.cell p → ℂ) (g : X.cell (p+1) → ZMod N → ℂ) : Op N (X.cell (p+1)) :=
  hamiltonian (star X p) (fun b => shift (Pi.single b 1)) J g

/-- Equation Hz. The clock at a single cell reads its coordinate. -/
def Hz (K : X.cell (p+1+1) → ℂ) (h : X.cell (p+1) → ZMod N → ℂ) : Op N (X.cell (p+1)) :=
  hamiltonian (plaquette X p) (fun b => clock (Pi.single b 1)) K h

theorem Hx_wave (J : X.cell p → ℂ) (g : X.cell (p+1) → ZMod N → ℂ) (j : X.Col (p+1)) :
    Hx X p J g *ᵥ wave j = (-score J g (X.boundary p j) j) • wave j := by
  refine hamiltonian_eigen _ _ _ _ _ _ _ (fun a => star_projection X p a j) ?_
  intro b
  rw [shift_wave, single_one_dotProduct]

theorem Hz_basis (K : X.cell (p+1+1) → ℂ) (h : X.cell (p+1) → ZMod N → ℂ)
    (s : X.Col (p+1)) :
    Hz X p K h *ᵥ Pi.single s 1 =
      (-score K h (X.d (p+1) s) s) • (Pi.single s 1 : State X p) := by
  refine hamiltonian_eigen _ _ _ _ _ _ _ (fun c => plaquette_projection X p c s) ?_
  intro b
  rw [clock_basis, dotProduct_single_one]

end
end PolymerGas.Quantum
