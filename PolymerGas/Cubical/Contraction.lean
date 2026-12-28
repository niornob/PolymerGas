import PolymerGas.Cubical.Box

/-! Contract one interval at a time. Only the closedness equations
on cells in the box are used. -/

namespace PolymerGas.Cubical

variable {d L : ℕ} [NeZero L] {R : Type} [CommRing R]

def boxArc (I : Segment L) (f : Cube (d+1) L → R) (n : ZMod L) (c : Cube d L) : R :=
  (-1 : R)^c.2.card * pathSum I.start (fun i => slab f i c) n

theorem boxArc_diff (I : Segment L) (f : Cube (d+1) L → R) (c : Cube d L)
    (hf : ∀ i, I.edge i → diff f (prism c i true) = 0)
    (n : ZMod L) (hn : I.vertex n) :
    diff (boxArc I f n) c = slice f n c - slice f I.start c := by
  have he (i : ZMod L) (hi : I.edge i) :
      diff (slab f i) c = -((-1 : R)^c.2.card) * (slice f (i+1) c - slice f i c) := by
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    exact (diff_vertical f c i).symm.trans (hf i hi)
  unfold boxArc
  rw [diff_parity, ← path_gradient I.start (fun i => slice f i c) n]
  unfold pathSum arc
  rw [diff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [he _ (I.before hn (Finset.mem_range.mp ht)), ← mul_assoc, neg_mul_neg, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

theorem boxArc_step (I : Segment L) (f : Cube (d+1) L → R) (c : Cube d L)
    (n : ZMod L) (hn : I.edge n) :
    (-1 : R)^c.2.card * (boxArc I f (n+1) c - boxArc I f n c) = slab f n c := by
  unfold boxArc
  rw [← mul_sub, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    path_edge I _ hn]

theorem box_contraction (B : Box d L) (f : Cube d L → R)
    (hf : ∀ c, Inside B c → diff f c = 0) :
    ∃ (g : Cube d L → R) (k : R), ∀ c, Inside B c →
      f c = diff g c + if c.2.card = 0 then k else 0 := by
  induction d with
  | zero =>
    refine ⟨0, f (0, ∅), ?_⟩
    rintro ⟨x, S⟩ _
    have he : x = 0 := by funext i; exact Fin.elim0 i
    have hs : S = ∅ := by ext i; exact Fin.elim0 i
    simp [diff, he, hs]
  | succ d ih =>
    let I := endAxis B
    have hbase (c) (hc : Inside (baseBox B) c) : diff (slice f I.start) c = 0 := by
      refine (diff_horizontal f c I.start).symm.trans ?_
      exact hf _ ((inside_prism _ _ _ _).mpr ⟨hc, I.first⟩)
    obtain ⟨g,k,hg⟩ := ih (baseBox B) (slice f I.start) hbase
    refine ⟨assemble (fun n c => g c + boxArc I f n c) (fun _ _ => 0), k, ?_⟩
    intro z hz
    obtain ⟨c,n,v,rfl⟩ := prism_cases z
    obtain ⟨hc,hn⟩ := (inside_prism _ _ _ _).mp hz
    cases v
    · have hslab (i) (hi : I.edge i) : diff f (prism c i true) = 0 :=
        hf _ ((inside_prism _ _ _ _).mpr ⟨hc,hi⟩)
      rw [diff_horizontal]
      simp only [assemble_prism, Bool.false_eq_true, if_false,
        show (prism c n false).2 = axes c.2 false from rfl, axes_card, add_zero]
      rw [diff_add, boxArc_diff I f c hslab n hn, hg c hc]
      change slice f n c = _
      ring
    · rw [diff_vertical]
      simp only [assemble_prism, Bool.false_eq_true, if_false, if_true,
        show (prism c n true).2 = axes c.2 true from rfl, axes_card, add_sub_add_left_eq_sub,
        Nat.succ_ne_zero, add_zero]
      rw [boxArc_step I f c n hn]
      simp [diff, slab]

end PolymerGas.Cubical
