import PolymerGas.Gas.Contact
import PolymerGas.Gas.Enumeration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! Record a parent closer to the root and a neighbor index for each nonroot
vertex. The resulting data determine all the labelled vertices. -/

namespace PolymerGas.Gas.Contact
open scoped Classical
noncomputable section

variable {I : Type} (G : Contact I) (u : I) (s : Finset I)

def Rooted : Prop := u ∈ s ∧ ∀ x ∈ s,
  Relation.ReflTransGen (fun i j => i ∈ s ∧ j ∈ s ∧ G.meet i j) u x

theorem rooted_support {R : Type} [Zero R] [DecidableEq R] [Fintype I]
    (x : I → R) (hx : G.Connected x) (hu : x u ≠ 0) :
    G.Rooted u (Finset.univ.filter fun i => x i ≠ 0) := by
  simpa only [Rooted, Finset.mem_filter, Finset.mem_univ, true_and, step] using
    (show x u ≠ 0 ∧ ∀ j, x j ≠ 0 → G.Reach x u j from ⟨hu, fun j hj => hx u j hu hj⟩)

abbrev Neighbor (i : I) := {j : I // G.meet i j ∧ j ≠ i}

def DegreeLE [Fintype I] [DecidableEq I] (Δ : ℕ) := ∀ i, Fintype.card (G.Neighbor i) ≤ Δ

private inductive Walk : I → ℕ → Prop
  | start : Walk u 0
  | next {x y n} : Walk x n → x ∈ s → G.meet x y → Walk y (n+1)

private theorem descending (hs : G.Rooted u s) :
    ∃ d : I → ℕ, ∀ x ∈ s, x ≠ u → ∃ y ∈ s, G.meet y x ∧ x ≠ y ∧ d y < d x := by
  have hex (x) (hx : x ∈ s) : ∃ n, Walk G u s x n := by
    have h := hs.2 x hx
    clear hx
    induction h with
    | refl => exact ⟨0, .start⟩
    | tail _ e ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, .next hn e.1 e.2.2⟩
  let d := fun x => if h : x ∈ s then Nat.find (hex x h) else 0
  have hw (x) (hx : x ∈ s) : Walk G u s x (d x) := by
    simp only [d, dif_pos hx]
    exact Nat.find_spec (hex x hx)
  refine ⟨d, ?_⟩
  intro x hx hne
  generalize he : d x = n
  have h := hw x hx
  rw [he] at h
  cases h with
  | start => exact (hne rfl).elim
  | @next y z k hpath hy hmeet =>
    have hle : d y ≤ k := by
      simp only [d, dif_pos hy]
      exact Nat.find_min' (hex y hy) hpath
    have lt : d y < k+1 := Nat.lt_succ_of_le hle
    exact ⟨y, hy, hmeet, fun heq => (ne_of_lt lt) (by rw [← heq, he]), lt⟩

private def atLabel {m : ℕ} (f : Fin m → I) : Option (Fin m) → I
  | none => u
  | some i => f i

private def Fits {m Δ : ℕ} (port : ∀ i, G.Neighbor i ↪ Fin Δ)
    (code : Fin m → Option (Fin m) × Fin Δ) (f : Fin m → I) : Prop :=
  ∀ i, ∃ y : G.Neighbor (atLabel u f (code i).1), y.val = f i ∧
    port _ y = (code i).2

variable {m Δ : ℕ}

private theorem unique_code (port : ∀ i, G.Neighbor i ↪ Fin Δ)
    (hs : G.Rooted u s) (f : Fin m → I)
    (hf : ∀ i, f i ∈ s ∧ f i ≠ u) (cover : ∀ x ∈ s, x ≠ u → ∃ i, f i = x) :
    ∃ code, Fits G u port code f ∧ ∀ g, Fits G u port code g → f = g := by
  obtain ⟨d, hd⟩ := descending G u s hs
  have step' (i : Fin m) : ∃ j : Option (Fin m),
      ∃ y : G.Neighbor (atLabel u f j), y.val = f i ∧ d (atLabel u f j) < d (f i) := by
    obtain ⟨x, hx, hm, hn, hlt⟩ := hd _ (hf i).1 (hf i).2
    by_cases h : x = u
    · subst x
      exact ⟨none, ⟨f i, hm, hn⟩, rfl, hlt⟩
    obtain ⟨j, rfl⟩ := cover x hx h
    exact ⟨some j, ⟨f i, hm, hn⟩, rfl, hlt⟩
  choose parent y hy hlt using step'
  let c := fun i => (parent i, port _ (y i))
  refine ⟨c, fun i => ⟨y i, hy i, rfl⟩, ?_⟩
  intro g hg
  funext i
  induction i using WellFounded.induction (measure (fun i => d (f i))).wf with
  | h i ih =>
    have hp : atLabel u f (parent i) = atLabel u g (parent i) := by
      cases he : parent i with
      | none => rfl
      | some j =>
        apply ih j
        have h := hlt i
        rw [he] at h
        exact h
    have hg' : ∃ z : G.Neighbor (atLabel u f (parent i)), z.val = g i ∧
        port _ z = port _ (y i) := by
      obtain ⟨z, hz, he⟩ := hg i
      change ∃ z : G.Neighbor (atLabel u f (parent i)), z.val = g i ∧ port _ z = (c i).2
      rw [hp]
      exact ⟨z, hz, he⟩
    obtain ⟨z, hz, he⟩ := hg'
    rw [← hy i, ← hz, (port _).injective he]

abbrev RootSets (n : ℕ) := {s : Finset I // G.Rooted u s ∧ s.card = n}

variable [Fintype I] [DecidableEq I]

/-- Every rooted support of m+1 vertices gives m! different encodings. Each
nonroot label has at most (m+1) choices of parent and Δ choices of neighbor. -/
theorem labelled_bound (hd : G.DegreeLE Δ) (m : ℕ) :
    Fintype.card (G.RootSets u (m+1)) * m.factorial ≤ ((m+1) * Δ) ^ m := by
  let port : ∀ i, G.Neighbor i ↪ Fin Δ := fun i =>
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hd i)).some
  let E := fun s : G.RootSets u (m+1) =>
    {f : Fin m → I // Function.Injective f ∧ Finset.univ.image f = s.val.erase u}
  have count (s : G.RootSets u (m+1)) : Fintype.card (E s) = m.factorial := by
    exact enumeration_card m _ (by rw [Finset.card_erase_of_mem s.property.1.1, s.property.2]; simp)
  have hc : Fintype.card (Σ s, E s) = Fintype.card (G.RootSets u (m+1)) * m.factorial := by
    rw [Fintype.card_sigma]
    simp [count]
  have codes (x : Σ s, E s) :
      ∃ c, Fits G u port c x.2.val ∧ ∀ g, Fits G u port c g → x.2.val = g := by
    refine unique_code G u x.1.val port x.1.property.1 x.2.val ?_ ?_
    · intro i
      have hi := Finset.mem_image_of_mem x.2.val (Finset.mem_univ i)
      rw [x.2.property.2] at hi
      exact (Finset.mem_erase.mp hi).symm
    · intro i hi hne
      have ha := Finset.mem_erase.mpr ⟨hne, hi⟩
      rw [← x.2.property.2] at ha
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
      exact ⟨j, hj⟩
  choose c fits unique using codes
  have inj : Function.Injective c := by
    intro x y he
    have eq := unique x y.2.val (he.symm ▸ fits y)
    have es : x.1 = y.1 := by
      have h := congrArg (fun f : Fin m → I => insert u (Finset.univ.image f)) eq
      dsimp only at h
      rw [x.2.property.2, y.2.property.2, Finset.insert_erase x.1.property.1.1,
        Finset.insert_erase y.1.property.1.1] at h
      exact Subtype.ext h
    rcases x with ⟨s, f⟩
    rcases y with ⟨t, g⟩
    change s = t at es
    subst t
    exact congrArg (Sigma.mk s) (show f = g from Subtype.ext eq)
  rw [← hc]
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using
    Fintype.card_le_of_injective c inj

end
end PolymerGas.Gas.Contact
