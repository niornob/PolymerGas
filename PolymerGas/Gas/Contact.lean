import PolymerGas.Geometry.Dual
import Mathlib.Logic.Relation

/-! Connected components of the occupied cells. The contact relation also sees
intersections of closures that leave no entry in a boundary matrix. -/

namespace PolymerGas.Gas
open Relation
open scoped Classical
noncomputable section

structure Contact (I : Type) where
  meet : I → I → Prop
  self : ∀ i, meet i i
  symm : Symmetric meet

namespace Contact

variable {I R : Type} [Zero R] (G : Contact I)

def ofClosures {P : Type} (faces : I → Set P) (h : ∀ i, (faces i).Nonempty) : Contact I where
  meet i j := ∃ v, v ∈ faces i ∧ v ∈ faces j
  self i := (h i).imp fun _ hv => ⟨hv, hv⟩
  symm := fun _ _ ⟨v, hi, hj⟩ => ⟨v, hj, hi⟩

def step (x : I → R) (i j : I) := x i ≠ 0 ∧ x j ≠ 0 ∧ G.meet i j

abbrev Reach (x : I → R) := ReflTransGen (G.step x)

def Connected (x : I → R) := ∀ i j, x i ≠ 0 → x j ≠ 0 → G.Reach x i j

def Apart (x y : I → R) := ∀ i j, x i ≠ 0 → y j ≠ 0 → ¬ G.meet i j

def piece (x : I → R) (i j : I) : R := if G.Reach x i j then x j else 0

variable {G} {x y : I → R} {i j : I}

theorem reverse (h : G.Reach x i j) : G.Reach x j i :=
  ReflTransGen.symmetric (fun _ _ h => ⟨h.2.1, h.1, G.symm h.2.2⟩) h

theorem reach_mono (h : G.Reach x i j) (sub : ∀ k, x k ≠ 0 → y k ≠ 0) : G.Reach y i j := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨sub _ e.1, sub _ e.2.1, e.2.2⟩

theorem piece_self (G : Contact I) (x : I → R) (i : I) : G.piece x i i = x i :=
  if_pos ReflTransGen.refl

theorem piece_ne : G.piece x i j ≠ 0 ↔ G.Reach x i j ∧ x j ≠ 0 := by
  unfold piece
  split <;> simp_all

theorem piece_eq (h : G.Reach x i j) : G.piece x i = G.piece x j := by
  funext k
  have he : G.Reach x i k ↔ G.Reach x j k :=
    ⟨fun hk => (reverse h).trans hk, fun hk => h.trans hk⟩
  simp only [piece, he]

theorem reach_piece (h : G.Reach x i j) : G.Reach (G.piece x i) i j := by
  induction h with
  | refl => exact .refl
  | tail h e ih =>
    exact ih.tail ⟨piece_ne.mpr ⟨h, e.1⟩, piece_ne.mpr ⟨h.tail e, e.2.1⟩, e.2.2⟩

theorem piece_connected (G : Contact I) (x : I → R) (i : I) : G.Connected (G.piece x i) := by
  intro j k hj hk
  exact (reverse (reach_piece (piece_ne.mp hj).1)).trans (reach_piece (piece_ne.mp hk).1)

theorem pieces_apart (h : G.piece x i ≠ G.piece x j) : G.Apart (G.piece x i) (G.piece x j) := by
  intro a b ha hb hab
  obtain ⟨hia, hxa⟩ := piece_ne.mp ha
  obtain ⟨hjb, hxb⟩ := piece_ne.mp hb
  exact h (piece_eq ((hia.tail ⟨hxa, hxb, hab⟩).trans (reverse hjb)))

theorem not_apart_self (G : Contact I) (hx : x ≠ 0) : ¬ G.Apart x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact fun h => h i i hi hi (G.self i)

/-- A connected part with no occupied neighbor outside it is the entire component. -/
theorem piece_unique (hy : G.Connected y) (hi : y i ≠ 0)
    (agree : ∀ j, y j ≠ 0 → x j = y j)
    (closed : ∀ j k, y j ≠ 0 → x k ≠ 0 → G.meet j k → y k ≠ 0) :
    G.piece x i = y := by
  have sub (j) (hj : y j ≠ 0) : x j ≠ 0 := by rwa [agree j hj]
  have stay (k) (hk : G.Reach x i k) : y k ≠ 0 := by
    induction hk with
    | refl => exact hi
    | tail _ e ih => exact closed _ _ ih e.2.1 e.2.2
  funext k
  unfold piece
  split
  · next h => exact agree k (stay k h)
  · next h => exact (by_contra fun hn => h (reach_mono (hy i k hi hn) sub) : y k = 0).symm

end Contact
end
end PolymerGas.Gas
