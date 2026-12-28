import PolymerGas

open PolymerGas PolymerGas.Gas PolymerGas.Gas.Contact

#print Contact.occupiedClosure
#check Contact.apart_iff_disjoint
#check Contact.localRows_of_faces
#print Contact.apart_iff_disjoint
#print Contact.localRows_of_faces
#print axioms Contact.apart_iff_disjoint
#print axioms Contact.localRows_of_faces
#print Contact.ofClosures
#print Contact.step
#print Contact.Reach
#print Contact.Connected
#print Contact.Apart
#print Contact.piece
#print Gas.Contact.LocalRows
#print Gas.Contact.Cycle
#print Gas.Contact.Polymer
#print Gas.Contact.Family
#print Gas.Contact.component
#print Gas.Contact.decompose
#print Gas.Contact.assemble
#print Gas.Contact.components
#print Gas.weight
#print Gas.phase

#check Gas.restrict_row
#check Contact.reverse
#check Contact.reach_mono
#check Contact.piece_self
#check Contact.piece_ne
#check Contact.piece_eq
#check Contact.reach_piece
#check Contact.piece_connected
#check Contact.pieces_apart
#check Contact.not_apart_self
#check Contact.piece_unique
#check Gas.Contact.piece_cycle
#check Gas.Contact.mem_decompose
#check Gas.Contact.assemble_apply
#check Gas.Contact.unique_at
#check Gas.Contact.assemble_agree
#check Gas.Contact.covered
#check Gas.Contact.piece_assemble
#check Gas.Contact.assemble_decompose
#check Gas.Contact.decompose_assemble
#check Gas.single_factor
#check Gas.weight_support
#check Gas.weight_family
#check Gas.wtM_dual
#check Gas.wtM_support
#check Gas.wtE_support
#check Gas.wtM_family
#check Gas.wtE_family
#check Gas.Contact.sum_families
#check Gas.Contact.assemble_sum
#check Gas.families

#print Gas.restrict_row
#print Contact.reverse
#print Contact.reach_mono
#print Contact.piece_self
#print Contact.piece_ne
#print Contact.piece_eq
#print Contact.reach_piece
#print Contact.piece_connected
#print Contact.pieces_apart
#print Contact.not_apart_self
#print Contact.piece_unique
#print Gas.Contact.piece_cycle
#print Gas.Contact.mem_decompose
#print Gas.Contact.assemble_apply
#print Gas.Contact.unique_at
#print Gas.Contact.assemble_agree
#print Gas.Contact.covered
#print Gas.Contact.piece_assemble
#print Gas.Contact.assemble_decompose
#print Gas.Contact.decompose_assemble
#print Gas.single_factor
#print Gas.weight_support
#print Gas.weight_family
#print Gas.wtM_dual
#print Gas.wtM_support
#print Gas.wtE_support
#print Gas.wtM_family
#print Gas.wtE_family
#print Gas.Contact.sum_families
#print Gas.Contact.assemble_sum
#print Gas.families

#print axioms Gas.restrict_row
#print axioms Contact.reverse
#print axioms Contact.reach_mono
#print axioms Contact.piece_self
#print axioms Contact.piece_ne
#print axioms Contact.piece_eq
#print axioms Contact.reach_piece
#print axioms Contact.piece_connected
#print axioms Contact.pieces_apart
#print axioms Contact.not_apart_self
#print axioms Contact.piece_unique
#print axioms Gas.Contact.piece_cycle
#print axioms Gas.Contact.mem_decompose
#print axioms Gas.Contact.assemble_apply
#print axioms Gas.Contact.unique_at
#print axioms Gas.Contact.assemble_agree
#print axioms Gas.Contact.covered
#print axioms Gas.Contact.piece_assemble
#print axioms Gas.Contact.assemble_decompose
#print axioms Gas.Contact.decompose_assemble
#print axioms Gas.single_factor
#print axioms Gas.weight_support
#print axioms Gas.weight_family
#print axioms Gas.wtM_dual
#print axioms Gas.wtM_support
#print axioms Gas.wtE_support
#print axioms Gas.wtM_family
#print axioms Gas.wtE_family
#print axioms Gas.Contact.sum_families
#print axioms Gas.Contact.assemble_sum
#print axioms Gas.families

#check Gas.Contact.components
#print axioms Gas.Contact.components

-- Empty row and empty family, including a nontrivial coefficient ring.
example (a x : Empty → ZMod 4) (p : Empty → Prop) [DecidablePred p] :
    (∑ i, a i * (if p i then x i else 0)) = 0 :=
  restrict_row a x p (by simp) (fun i => nomatch i)

example {I J R : Type} [Fintype I] [CommRing R] {G : Contact I}
    {A : Matrix J I R} (loc : G.LocalRows A) :
    (decompose loc 0).val = ∅ := by
  ext a
  rw [mem_decompose]
  simp

example {I J R : Type} [Fintype I] [CommRing R] {G : Contact I}
    {A : Matrix J I R} (a : G.Polymer A) : ¬ G.Apart a.val a.val :=
  G.not_apart_self a.property.2.1

example (g : ZMod 4 → ℂ) (h : g 0 = 1) :
    g (∑ i ∈ (∅ : Finset (Fin 3)), (i.val : ZMod 4)) =
      ∏ i ∈ (∅ : Finset (Fin 3)), g (i.val : ZMod 4) :=
  single_factor _ _ _ h (by simp)

namespace PathTest

-- Three consecutive closed intervals. The two endpoints meet only after
-- the extra vertex is inserted into the first and last closures.
private def faces (i : Fin 3) : Set (Fin 4) := {v | v.val = i.val ∨ v.val = i.val + 1}
private def path : Contact (Fin 3) :=
  ofClosures faces fun i => ⟨i.castSucc, Or.inl rfl⟩
private def triangle : Contact (Fin 3) :=
  ofClosures (fun i => faces i ∪ {v | v.val = 0 ∧ i.val = 2})
    fun i => ⟨i.castSucc, Or.inl (Or.inl rfl)⟩
private def x (i : Fin 3) : ZMod 4 := if i = 0 then 1 else if i = 1 then 0 else 2
private def y (i : Fin 3) : ZMod 4 := if i = 0 then 1 else if i = 1 then 3 else 2

private theorem separated : ¬ path.Reach x 0 2 := by
  have stay (k : Fin 3) (hk : path.Reach x 0 k) : k = 0 := by
    induction hk with
    | refl => rfl
    | @tail j k _ h ih =>
      subst j
      obtain ⟨_, hn, v, hv, hk⟩ := h
      change v.val = 0 ∨ v.val = 0 + 1 at hv
      change v.val = k.val ∨ v.val = k.val + 1 at hk
      have h1 : k ≠ 1 := fun e => hn (by rw [e]; rfl)
      omega
  exact fun h => (by decide : (2 : Fin 3) ≠ 0) (stay _ h)

example : path.piece x 0 2 = 0 := if_neg separated

example : path.Apart (path.piece x 0) (path.piece x 2) := by
  apply pieces_apart
  intro he
  have hz := congrFun he 2
  rw [piece_self, show path.piece x 0 2 = 0 from if_neg separated] at hz
  exact (by decide : (0 : ZMod 4) ≠ x 2) hz

example : path.Reach y 0 2 := by
  have h : path.Reach y 0 1 :=
    .single ⟨by decide, by decide, 1, Or.inr rfl, Or.inl rfl⟩
  exact h.tail ⟨by decide, by decide, 2, Or.inr rfl, Or.inl rfl⟩

example : triangle.piece x 0 = triangle.piece x 2 := by
  apply piece_eq
  exact .single ⟨by decide, by decide, 0, Or.inl (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩

-- A nonzero incidence can kill a nonzero label over a composite modulus.
private def row : Matrix Unit (Fin 3) (ZMod 4) :=
  Matrix.of fun _ i => if i = 2 then 2 else 0

private theorem local_row : path.LocalRows row := by
  intro u i j hi hj
  have fi : i = 2 := by by_contra hn; simp [row, hn] at hi
  have fj : j = 2 := by by_contra hn; simp [row, hn] at hj
  rw [fi, fj]
  exact path.self 2

private theorem zero_row : row.mulVecLin x = 0 := by
  funext u
  change (∑ i, row u i * x i) = 0
  rw [Finset.sum_eq_single 2]
  · change (2 : ZMod 4) * 2 = 0
    decide
  · intro j _ hj
    simp [row, hj]
  · simp

example : row.mulVecLin (path.piece x 2) = 0 :=
  piece_cycle local_row ⟨x, zero_row⟩ 2

end PathTest
