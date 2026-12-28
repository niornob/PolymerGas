import PolymerGas.Cubical.Grid
import PolymerGas.Cubical.Localization

/-! Local correction of a connected spatial syndrome. Choose the root
and filling from the labelled component alone. -/
namespace PolymerGas.Cubical.Grid
noncomputable section

variable {N d L n : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X d L) {p : ℤ}

omit [NeZero N] in
theorem spatial_support (z : X.Col p) (hc : (G.touch p).Connected z)
    {a : X.cell p} (ha : z a ≠ 0) (hn : (sites z).card ≤ n) (hL : 2*n+2 < L) :
    Supported (G.region (around (G.coord p a).val.1 n hL) p) z := by
  intro b hb
  refine localize (fun i => (G.coord p i).val) ?_ hc ha hn hL hb
  rintro i j ⟨c,hi,hj⟩ k
  exact face_step hi hj k

abbrev Component (p : ℤ) := (G.touch (p+1)).Polymer (X.bd p)

theorem spatial_filling (hp : 0 < p+1) (z : G.Component p)
    (hn : (sites z.val).card ≤ n) (hL : 2*n+2 < L) :
    ∃ (B : Box d L) (y : X.Col (p+1+1)), (∀ i, (B i).width = 2*n+2) ∧
      Supported (G.region B (p+1)) z.val ∧ Supported (G.region B (p+1+1)) y ∧
      X.boundary (p+1) y = z.val := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp z.property.2.1
  let B := around (G.coord (p+1) a).val.1 n hL
  have hs : Supported (G.region B (p+1)) z.val :=
    G.spatial_support _ z.property.2.2 ha hn hL
  obtain ⟨y,hy,he⟩ := supported_filling (G.exactOn B p hp) z.val z.property.1 hs
  exact ⟨B,y,fun _ => rfl,hs,hy,he⟩

theorem piece_filling (hp : 0 < p+1) (x : X.Col (p+1)) (hx : X.boundary p x = 0)
    (a : X.cell (p+1)) (ha : x a ≠ 0) (hn : (sites ((G.touch (p+1)).piece x a)).card ≤ n)
    (hL : 2*n+2 < L) :
    ∃ (B : Box d L) (y : X.Col (p+1+1)), (∀ i, (B i).width = 2*n+2) ∧
      Supported (G.region B (p+1)) ((G.touch (p+1)).piece x a) ∧
      Supported (G.region B (p+1+1)) y ∧ X.boundary (p+1) y = (G.touch (p+1)).piece x a :=
  G.spatial_filling hp (Gas.Contact.component (G.rows p) ⟨x,hx⟩ ⟨a,ha⟩) hn hL

open scoped Classical

/-- A fixed choice for each labelled component. Larger components contribute zero. -/
def correction (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (z : G.Component p) :
    X.Col (p+1+1) :=
  if hn : (sites z.val).card ≤ t then
    (G.spatial_filling hp z hn hL).choose_spec.choose
  else 0

theorem correction_small (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (z : G.Component p)
    (hn : (sites z.val).card ≤ t) :
    ∃ B : Box d L, (∀ i, (B i).width = 2*t+2) ∧ Supported (G.region B (p+1)) z.val ∧
      Supported (G.region B (p+1+1)) (G.correction hp t hL z) ∧
      X.boundary (p+1) (G.correction hp t hL z) = z.val := by
  rw [correction, dif_pos hn]
  exact ⟨_,(G.spatial_filling hp z hn hL).choose_spec.choose_spec⟩

theorem correction_large (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (z : G.Component p)
    (hn : t < (sites z.val).card) : G.correction hp t hL z = 0 := by
  rw [correction, dif_neg (not_le.mpr hn)]

end
end PolymerGas.Cubical.Grid
