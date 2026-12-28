import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise

namespace PolymerGas.Gauge

theorem greedy_pack {I : Type} (R : I → I → Prop) [DecidableRel R]
    (hr : ∀ i, R i i) (hs : Symmetric R) (S₀ : Finset I) (D : ℕ)
    (hb : ∀ i ∈ S₀, (S₀.filter (R i)).card ≤ D) :
    ∃ T : Finset I, T ⊆ S₀ ∧ (T : Set I).Pairwise (fun i j => ¬ R i j) ∧
      S₀.card ≤ T.card * D := by
  classical
  induction S₀ using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = ∅
    · subst S
      exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
    let U := S.filter fun j => ¬ R a j
    have hu : U ⊆ S := Finset.filter_subset _ _
    have hn : a ∉ U := by simp [U, hr a]
    have hlt : U ⊂ S := ⟨hu, fun he => hn (he ha)⟩
    have hU (i) (hi : i ∈ U) : (U.filter (R i)).card ≤ D :=
      (Finset.card_le_card (show U.filter (R i) ⊆ S.filter (R i) from by
        intro j hj
        exact Finset.mem_filter.mpr ⟨hu (Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2⟩)).trans (hb i (hu hi))
    obtain ⟨T,ht,hp,hb'⟩ := ih U hlt hU
    refine ⟨insert a T, Finset.insert_subset_iff.mpr ⟨ha, ht.trans hu⟩, ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hiT <;>
        rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact (hij rfl).elim
      · exact (Finset.mem_filter.mp (ht hjT)).2
      · exact fun h => (Finset.mem_filter.mp (ht hiT)).2 (hs h)
      · exact hp hiT hjT hij
    · have hsplit : (S.filter (R a)).card + U.card = S.card :=
        Finset.card_filter_add_card_filter_not _
      rw [Finset.card_insert_of_notMem (fun haT => hn (ht haT)), Nat.add_mul, Nat.one_mul,
        Nat.add_comm, ← hsplit]
      exact Nat.add_le_add (hb a ha) hb'

end PolymerGas.Gauge
