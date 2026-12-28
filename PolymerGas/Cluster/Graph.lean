import PolymerGas.Gas.Mixed

/-! Graphs on positions. A two-colouring constant across each edge is constant
on each component. This cut formulation avoids a choice of path. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V : Type}

/-- An undirected edge is stored as a pair, with the smaller position first. -/
def edges [LinearOrder V] (s : Finset V) : Finset (V × V) :=
  (s ×ˢ s).filter fun e => e.1 < e.2

def Linked (g : Finset (V × V)) (x y : V) : Prop :=
  ∀ c : V → Bool, (∀ e ∈ g, c e.1 = c e.2) → c x = c y

def Spans (s : Finset V) (g : Finset (V × V)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Linked g x y

theorem link_edge {g : Finset (V × V)} {e : V × V} (he : e ∈ g) :
    Linked g e.1 e.2 := fun _ h => h e he

theorem link_mono {g h : Finset (V × V)} {x y : V} (gh : g ⊆ h)
    (hx : Linked g x y) : Linked h x y :=
  fun c hc => hx c (fun e he => hc e (gh he))

theorem spans_mono {g h : Finset (V × V)} {s : Finset V} (gh : g ⊆ h)
    (hs : Spans s g) : Spans s h :=
  fun x hx y hy => link_mono gh (hs x hx y hy)

variable [LinearOrder V] {P : Type}

def connected (s : Finset V) : Finset (Finset (V × V)) :=
  (edges s).powerset.filter (Spans s)

def edgeWeight (ζ : P → P → ℂ) (u : V → P) (e : V × V) : ℂ :=
  ζ (u e.1) (u e.2)

/-- The empty vertex set contributes to the partition function only. -/
def phi (ζ : P → P → ℂ) (u : V → P) (s : Finset V) : ℂ :=
  if s.Nonempty then ∑ g ∈ connected s, ∏ e ∈ g, edgeWeight ζ u e else 0

def factor (ζ : P → P → ℂ) (u : V → P) (s : Finset V) : ℂ :=
  ∏ e ∈ edges s, (1 + edgeWeight ζ u e)

theorem mem_edges {s : Finset V} {e : V × V} :
    e ∈ edges s ↔ e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 < e.2 := by
  simp [edges, and_assoc]

theorem mem_connected {s : Finset V} {g : Finset (V × V)} :
    g ∈ connected s ↔ g ⊆ edges s ∧ Spans s g := by
  simp [connected]

theorem expand_graphs (ζ : P → P → ℂ) (u : V → P) (s : Finset V) :
    factor ζ u s = ∑ g ∈ (edges s).powerset, ∏ e ∈ g, edgeWeight ζ u e :=
  Finset.prod_one_add _

theorem factor_pairs (ζ : P → P → ℂ) (u : V → P) (s : Finset V) :
    factor ζ u s = ∏ i ∈ s, ∏ j ∈ s with i < j, (1 + ζ (u i) (u j)) := by
  simp only [factor, edges, Finset.prod_filter, Finset.prod_product, edgeWeight]

theorem repeat_zero (ζ : P → P → ℂ) (hd : ∀ a, ζ a a = -1)
    (u : V → P) (s : Finset V) (h : ¬ Set.InjOn u s) : factor ζ u s = 0 := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have aux (i j : V) (hi : i ∈ s) (hj : j ∈ s) (hlt : i < j) (eq : u i = u j) :
      factor ζ u s = 0 := by
    apply Finset.prod_eq_zero ((mem_edges (e := (i,j))).mpr ⟨hi,hj,hlt⟩)
    simp [edgeWeight, eq, hd]
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · exact aux x y hx hy hlt he
  · exact aux y x hy hx hlt he.symm

theorem phi_singleton (ζ : P → P → ℂ) (u : V → P) (x : V) :
    phi ζ u {x} = 1 := by
  have h : edges {x} = ∅ := by
    ext ⟨i,j⟩
    simp [mem_edges]
    grind
  have h' : Spans {x} ∅ := by simp [Spans, Linked]
  simp [phi, connected, h, Finset.filter_singleton, h']

theorem mixed_factor {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
    (w : α → ℂ) (v : β → ℂ) (p : α → β → ℂ) {n : ℕ} (u : Fin n → α ⊕ β) :
    Gas.tupleTerm R S w v p n u =
      (∏ i, Sum.elim w v (u i)) * factor (Gas.zeta R S p) u Finset.univ := by
  rw [factor_pairs]
  rfl

end
end PolymerGas.Cluster
