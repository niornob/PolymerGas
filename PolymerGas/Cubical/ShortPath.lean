import PolymerGas.Gas.Contact

/-! A connected support with n sites has occupied paths of at most n−1 steps.
Keep a bound for every site visited so far, even after revisiting a site. -/

namespace PolymerGas.Cubical
open scoped Classical
noncomputable section

variable {I R : Type} [Zero R] {G : Gas.Contact I} {x : I → R} {a b : I}

inductive Steps (E : I → I → Prop) (i : I) : I → ℕ → Prop
  | start : Steps E i i 0
  | next {j k : I} {n : ℕ} : Steps E i j n → E j k → Steps E i k (n+1)

def sites [Fintype I] (x : I → R) : Finset I := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem mem_sites [Fintype I] (i : I) : i ∈ sites x ↔ x i ≠ 0 := by
  simp [sites]

theorem visited_paths (ha : x a ≠ 0) (h : G.Reach x a b) :
    ∃ S : Finset I, b ∈ S ∧ (∀ j ∈ S, x j ≠ 0) ∧
      ∀ j ∈ S, ∃ n < S.card, Steps (G.step x) a j n := by
  induction h with
  | refl =>
    refine ⟨{a}, by simp, by simpa using ha, ?_⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨0, by simp, .start⟩
  | @tail j k _ e ih =>
    obtain ⟨S,hj,hs,hpath⟩ := ih
    by_cases hk : k ∈ S
    · exact ⟨S,hk,hs,hpath⟩
    refine ⟨insert k S, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact e.2.1
      exact hs i hi
    · intro i hi
      rw [Finset.card_insert_of_notMem hk]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · obtain ⟨n,hn,hp⟩ := hpath j hj
        exact ⟨n+1, Nat.succ_lt_succ hn, hp.next e⟩
      obtain ⟨n,hn,hp⟩ := hpath i hi
      exact ⟨n, by omega, hp⟩

theorem short_path [Fintype I] (ha : x a ≠ 0) (h : G.Reach x a b) :
    ∃ n < (sites x).card, Steps (G.step x) a b n := by
  obtain ⟨S,hb,hs,hpath⟩ := visited_paths ha h
  have sub : S ⊆ sites x := fun i hi => (mem_sites i).mpr (hs i hi)
  obtain ⟨n,hn,hp⟩ := hpath b hb
  exact ⟨n, lt_of_lt_of_le hn (Finset.card_le_card sub), hp⟩

def Nearby {L : ℕ} (a b : ZMod L) : Prop := b = a ∨ b = a+1 ∨ b = a-1

theorem lift_steps {L n : ℕ} {E : I → I → Prop} (f : I → ZMod L)
    (hf : ∀ i j, E i j → Nearby (f i) (f j)) (h : Steps E a b n) :
    ∃ t : ℤ, -(n : ℤ) ≤ t ∧ t ≤ n ∧ f b = f a + (t : ZMod L) := by
  induction h with
  | start => exact ⟨0, by simp⟩
  | @next i j n _ e ih =>
    obtain ⟨t,hl,hu,ht⟩ := ih
    rcases hf i j e with he | he | he
    · exact ⟨t, by omega, by omega, he.trans ht⟩
    · exact ⟨t+1, by omega, by omega, by rw [he, ht, Int.cast_add, Int.cast_one, add_assoc]⟩
    · exact ⟨t-1, by omega, by omega, by rw [he, ht, Int.cast_sub, Int.cast_one, add_sub_assoc]⟩

end
end PolymerGas.Cubical
