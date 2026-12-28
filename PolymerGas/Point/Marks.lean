import PolymerGas.Point.Sites
import PolymerGas.Point.Aggregate

/-! A binary activity flag distinguishes the empty edge from a pair of vanishing powers. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N))

abbrev Mark (N : ℕ) := ZMod 2 × ZMod N × ZMod N
abbrev Field := Site X → Mark N

def markOk : Site X → Mark N → Prop
  | .inl _, m => m.1 = 0 ∧ m.2.2 = 0
  | .inr (.inl _), m => m = 0 ∨ m.1 = 1
  | .inr (.inr _), m => m.1 = 0 ∧ m.2.2 = 0

def labels (x : Field X) : X.Col 0 := fun a => (x (.inl a)).2.1
def flux (x : Field X) : X.Col ((0:ℤ)+1+1) := fun c => (x (.inr (.inr c))).2.1
def powersOf (x : Field X) : Powers X :=
  (fun b => (x (.inr (.inl b))).2.1, fun b => (x (.inr (.inl b))).2.2)
def edgesOf (x : Field X) := Finset.univ.filter fun b => x (.inr (.inl b)) ≠ 0

def encode (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1))) (σ : X.Col ((0:ℤ)+1+1))
    (p : Powers X) : Field X
  | .inl a => (0,l a,0)
  | .inr (.inl b) => if b ∈ E then (1,p.1 b,p.2 b) else 0
  | .inr (.inr c) => (0,σ c,0)

structure Legal (x : Field X) : Prop where
  shape : ∀ i, markOk X i (x i)
  shift : (powersOf X x).1 = X.d 0 (labels X x)
  boundary : X.boundary 0 (powersOf X x).2 = 0
  closed : X.d ((0:ℤ)+1+1) (flux X x) = 0

theorem mark_zero (i : Site X) : markOk X i 0 := by
  rcases i with a | b | c
  · exact ⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact ⟨rfl,rfl⟩

theorem encode_ok (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1))) (σ : X.Col ((0:ℤ)+1+1))
    (p : Powers X) (i : Site X) : markOk X i (encode X l E σ p i) := by
  rcases i with a | b | c
  · exact ⟨rfl,rfl⟩
  · simp only [encode,markOk]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact ⟨rfl,rfl⟩

theorem encode_edges (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1))) (σ : X.Col ((0:ℤ)+1+1))
    (p : Powers X) : edgesOf X (encode X l E σ p) = E := by
  ext b
  simp only [edgesOf,Finset.mem_filter,Finset.mem_univ,true_and,encode]
  split
  · next h => exact iff_of_true (fun he => one_ne_zero (congrArg Prod.fst he)) h
  · next h => exact iff_of_false (not_not.mpr rfl) h

theorem encode_recover (x : Field X) (h : ∀ i, markOk X i (x i)) :
    encode X (labels X x) (edgesOf X x) (flux X x) (powersOf X x) = x := by
  funext i
  specialize h i
  rcases i with a | b | c
  · exact Prod.ext h.1.symm (Prod.ext rfl h.2.symm)
  · simp only [encode,edgesOf,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · next hn => exact Prod.ext (Or.resolve_left h hn).symm rfl
    · next hn => exact (not_not.mp hn).symm
  · exact Prod.ext h.1.symm (Prod.ext rfl h.2.symm)

end
end PolymerGas.Point
