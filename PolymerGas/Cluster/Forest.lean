import PolymerGas.Cluster.Graph

/-! Kruskal's rule. Earlier rejected edges do not change the components.
In a forest every edge admits a cut separating just that edge. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def Forest (g : Finset (V × V)) : Prop :=
  ∀ e ∈ g, ¬ Linked (g.erase e) e.1 e.2

omit [DecidableEq V] in
private theorem separating {g : Finset (V × V)} {x y : V} (h : ¬ Linked g x y) :
    ∃ c : V → Bool, (∀ e ∈ g, c e.1 = c e.2) ∧ c x ≠ c y := by
  unfold Linked at h
  push Not at h
  exact h

private theorem xor_equal {a b c d : Bool} (h : a ≠ b) (h' : c ≠ d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem forest_insert {g : Finset (V × V)} {f : V × V}
    (hg : Forest g) (hf : ¬ Linked g f.1 f.2) : Forest (insert f g) := by
  intro e he heq
  rcases Finset.mem_insert.mp he with rfl | he
  · exact hf (link_mono (by intro a ha; simp at ha; tauto) heq)
  obtain ⟨c, hc, hne⟩ := separating (hg e he)
  obtain ⟨d, hd, hdiff⟩ := separating hf
  by_cases h : c f.1 = c f.2
  · apply hne
    apply heq c
    intro a ha
    obtain ⟨hne',ha'⟩ := Finset.mem_erase.mp ha
    rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact h
    · exact hc a (Finset.mem_erase.mpr ⟨hne',ha'⟩)
  · have aux := heq (fun x => xor (c x) (d x)) (by
      intro a ha
      obtain ⟨hne',ha'⟩ := Finset.mem_erase.mp ha
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact xor_equal h hdiff
      · dsimp only
        rw [hc a (Finset.mem_erase.mpr ⟨hne',ha'⟩), hd a ha'])
    dsimp only at aux
    rw [hd e he] at aux
    cases h₃ : d e.2 <;> simp [h₃, hne] at aux

variable (k : V × V → ℕ)

def before (g : Finset (V × V)) (n : ℕ) := g.filter fun e => k e < n

def keep (g : Finset (V × V)) :=
  g.filter fun e => ¬ Linked (before k g (k e)) e.1 e.2

section
omit [DecidableEq V]

theorem keep_sub (g : Finset (V × V)) : keep k g ⊆ g := Finset.filter_subset _ _

theorem keep_link {g : Finset (V × V)} {x y : V} {n : ℕ} :
    Linked (before k (keep k g) n) x y ↔ Linked (before k g n) x y := by
  constructor
  · exact link_mono (Finset.filter_subset_filter _ (keep_sub k g))
  · intro h c hc
    apply h c
    suffices ∀ m ≤ n, ∀ e ∈ before k g m, c e.1 = c e.2 from this n le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm e he
      obtain ⟨he,hlt⟩ := Finset.mem_filter.mp he
      by_cases hl : Linked (before k g (k e)) e.1 e.2
      · exact hl c (ih (k e) hlt (by omega))
      · exact hc e (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hl⟩, by omega⟩)

theorem keep_spans {g : Finset (V × V)} {s : Finset V} (h : Spans s g) :
    Spans s (keep k g) := by
  intro x hx y hy c hc
  apply h x hx y hy c
  intro e he
  apply (keep_link k (g := g) (n := k e + 1)).mpr
    (link_edge (e := e) (Finset.mem_filter.mpr ⟨he, Nat.lt_succ_self _⟩)) c
  exact fun a ha => hc a (Finset.mem_filter.mp ha).1

end

theorem keep_eq {g : Finset (V × V)} (hg : Forest g) : keep k g = g := by
  refine Finset.Subset.antisymm (keep_sub k g) ?_
  intro e he
  refine Finset.mem_filter.mpr ⟨he, fun h => hg e he (link_mono ?_ h)⟩
  intro a ha
  obtain ⟨ha,hlt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ hlt,ha⟩

theorem keep_forest (hk : Function.Injective k) (g : Finset (V × V)) :
    Forest (keep k g) := by
  have aux (n : ℕ) : Forest (before k (keep k g) n) := by
    induction n with
    | zero => simp [Forest, before]
    | succ n ih =>
      by_cases h : ∃ f ∈ keep k g, k f = n
      · obtain ⟨f,hf,rfl⟩ := h
        have eq : before k (keep k g) (k f + 1) = insert f (before k (keep k g) (k f)) := by
          ext e
          simp only [before, Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff]
          rw [le_iff_lt_or_eq, hk.eq_iff]
          grind
        rw [eq]
        exact forest_insert ih (fun hl => (Finset.mem_filter.mp hf).2 ((keep_link k).mp hl))
      · have eq : before k (keep k g) (n+1) = before k (keep k g) n := by
          ext e
          simp only [before, Finset.mem_filter]
          grind
        rwa [eq]
  have eq : before k (keep k g) ((keep k g).sup k + 1) = keep k g :=
    Finset.filter_true_of_mem fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
  exact eq ▸ aux ((keep k g).sup k + 1)

end
end PolymerGas.Cluster
