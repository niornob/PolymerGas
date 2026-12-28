import PolymerGas.Thermal.TupleLift
import PolymerGas.Activity.Span

/-! Grow a connected set of positions across a cut. Charge the diameter
of each new band and the one-block gap only on first entry. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Cluster

variable {m : ℕ}

def AdjacentBands (A B : Set (ZMod m)) :=
  ∃ x ∈ A, ∃ y ∈ B, Span 1 x y

theorem AdjacentBands.flip {A B : Set (ZMod m)} (h : AdjacentBands A B) :
    AdjacentBands B A := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact ⟨y,hy,x,hx,hxy.symm⟩

variable {V : Type} [Fintype V] {g : Finset (V × V)} (A : V → Set (ZMod m))
    (d : V → ℕ) (hs : Spans Finset.univ g)
    (hd : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, Span (d i) x y)
    (ha : ∀ e ∈ g, AdjacentBands (A e.1) (A e.2))

include hs in
theorem spanning_exit (S : Finset V) (hn : S.Nonempty) (hu : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∉ S, (i,j) ∈ g ∨ (j,i) ∈ g := by
  obtain ⟨i,hi⟩ := hn
  by_contra! h
  apply hu
  apply Finset.eq_univ_of_forall
  intro j
  have he := hs i (Finset.mem_univ _) j (Finset.mem_univ _) (fun k => decide (k ∈ S))
  have hh : ∀ e ∈ g, decide (e.1 ∈ S) = decide (e.2 ∈ S) := by
    rintro ⟨x,y⟩ he'
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [hx,hy]
    · exact ((h x hx y hy).1 he').elim
    · exact ((h y hy x hx).2 he').elim
    · simp [hx,hy]
  simpa [hi] using he hh

include hs hd ha in
theorem spanning_bands (x : ZMod m) (i : V) (hx : x ∈ A i) :
    ∀ j, ∀ y ∈ A j, Span (∑ k, (d k + 1)) x y := by
  let good (S : Finset V) := S.Nonempty ∧
    ∀ j ∈ S, ∀ y ∈ A j, Span (∑ k ∈ S, (d k + 1)) x y
  have hstart : good {i} := by
    refine ⟨Finset.singleton_nonempty _,?_⟩
    intro j hj y hy
    obtain rfl := Finset.mem_singleton.mp hj
    exact (hd _ _ hx _ hy).mono (by simp)
  let F := Finset.univ.filter good
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card
    ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstart⟩⟩
  have hg := (Finset.mem_filter.mp hS).2
  have hu : S = Finset.univ := by
    by_contra hn
    obtain ⟨j,hj,k,hk,he⟩ := spanning_exit hs S hg.1 hn
    have h : AdjacentBands (A j) (A k) := he.elim
      (fun h => ha (j,k) h) (fun h => (ha (k,j) h).flip)
    obtain ⟨u,hu,v,hv,huv⟩ := h
    have hnew : good (insert k S) := by
      refine ⟨Finset.insert_nonempty _ _,?_⟩
      intro l hl w hw
      rw [Finset.sum_insert hk]
      rcases Finset.mem_insert.mp hl with rfl | hm
      · exact (((hg.2 j hj u hu).trans huv).trans (hd _ _ hv _ hw)).mono (by omega)
      · exact (hg.2 l hm w hw).mono (by omega)
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnew⟩)
    rw [Finset.card_insert_of_notMem hk] at this
    omega
  subst S
  exact fun j => hg.2 j (Finset.mem_univ _)

end
end PolymerGas.Thermal
