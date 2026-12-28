import PolymerGas

/-! Audit the small gas, both suppression bounds and the large-family estimates. -/

open PolymerGas PolymerGas.Activity PolymerGas.Cubical
open scoped Classical
noncomputable section

#check PolymerGas.Activity.capacity
#check PolymerGas.Activity.nearRoots
#check PolymerGas.Activity.candidates
#check PolymerGas.Activity.primalBd
#check PolymerGas.Activity.dualBd
#check PolymerGas.Activity.Paired
#check PolymerGas.Activity.electricZ
#check PolymerGas.Activity.magneticZ
#check PolymerGas.Activity.Reaches
#check PolymerGas.Activity.roots
#check PolymerGas.Activity.major
#check PolymerGas.Activity.largeCost
#check PolymerGas.Activity.RootBound
#check PolymerGas.Activity.sizeIndex
#check PolymerGas.Activity.Small
#check PolymerGas.Activity.supp
#check PolymerGas.Activity.Local
#check PolymerGas.Activity.filling
#check PolymerGas.Activity.familyMultiplier
#check PolymerGas.Activity.Electric
#check PolymerGas.Activity.Magnetic
#check PolymerGas.Activity.unpair
#check PolymerGas.Activity.pairPhase
#check PolymerGas.Activity.separated
#check PolymerGas.Activity.siteSize
#check PolymerGas.Activity.pairKernel
#check PolymerGas.Activity.errorBound
#check PolymerGas.Activity.Span
#check PolymerGas.Activity.Close
#check PolymerGas.Activity.Bounds
#check PolymerGas.Activity.Test
#check PolymerGas.Activity.Labels
#check PolymerGas.Activity.testSize
#check PolymerGas.Activity.exclude
#check PolymerGas.Activity.testPhaseE
#check PolymerGas.Activity.testPhaseM
#check PolymerGas.Activity.multiplier
#check PolymerGas.Activity.ratio
#check PolymerGas.Activity.volume
#check PolymerGas.Activity.traceE
#check PolymerGas.Activity.traceM
#check PolymerGas.Activity.InWindow

#check PolymerGas.Activity.near_card
#print PolymerGas.Activity.near_card
#print axioms PolymerGas.Activity.near_card

#check PolymerGas.Activity.candidates_card
#print PolymerGas.Activity.candidates_card
#print axioms PolymerGas.Activity.candidates_card

#check PolymerGas.Activity.candidate
#print PolymerGas.Activity.candidate
#print axioms PolymerGas.Activity.candidate

#check PolymerGas.Activity.primalBd_val
#print PolymerGas.Activity.primalBd_val
#print axioms PolymerGas.Activity.primalBd_val

#check PolymerGas.Activity.dualBd_val
#print PolymerGas.Activity.dualBd_val
#print axioms PolymerGas.Activity.dualBd_val

#check PolymerGas.Activity.pairPhase_canonical
#print PolymerGas.Activity.pairPhase_canonical
#print axioms PolymerGas.Activity.pairPhase_canonical

#check PolymerGas.Activity.cluster_bounds
#print PolymerGas.Activity.cluster_bounds
#print axioms PolymerGas.Activity.cluster_bounds

#check PolymerGas.Activity.crossing_space
#print PolymerGas.Activity.crossing_space
#print axioms PolymerGas.Activity.crossing_space

#check PolymerGas.Activity.Paired.symm
#print PolymerGas.Activity.Paired.symm
#print axioms PolymerGas.Activity.Paired.symm

#check PolymerGas.Activity.crossing
#print PolymerGas.Activity.crossing
#print axioms PolymerGas.Activity.crossing

#check PolymerGas.Activity.vertex_or_end
#print PolymerGas.Activity.vertex_or_end
#print axioms PolymerGas.Activity.vertex_or_end

#check PolymerGas.Activity.extended_bounds
#print PolymerGas.Activity.extended_bounds
#print axioms PolymerGas.Activity.extended_bounds

#check PolymerGas.Activity.family_electric
#print PolymerGas.Activity.family_electric
#print axioms PolymerGas.Activity.family_electric

#check PolymerGas.Activity.family_magnetic
#print PolymerGas.Activity.family_magnetic
#print axioms PolymerGas.Activity.family_magnetic

#check PolymerGas.Activity.geometric_cut
#print PolymerGas.Activity.geometric_cut
#print axioms PolymerGas.Activity.geometric_cut

#check PolymerGas.Activity.root_cover
#print PolymerGas.Activity.root_cover
#print axioms PolymerGas.Activity.root_cover

#check PolymerGas.Activity.touch_reaches
#print PolymerGas.Activity.touch_reaches
#print axioms PolymerGas.Activity.touch_reaches

#check PolymerGas.Activity.hit_reaches
#print PolymerGas.Activity.hit_reaches
#print axioms PolymerGas.Activity.hit_reaches

#check PolymerGas.Activity.layer_budget
#print PolymerGas.Activity.layer_budget
#print axioms PolymerGas.Activity.layer_budget

#check PolymerGas.Activity.interaction_sum
#print PolymerGas.Activity.interaction_sum
#print axioms PolymerGas.Activity.interaction_sum

#check PolymerGas.Activity.largeCost_zero
#print PolymerGas.Activity.largeCost_zero
#print axioms PolymerGas.Activity.largeCost_zero

#check PolymerGas.Activity.large_root_sum
#print PolymerGas.Activity.large_root_sum
#print axioms PolymerGas.Activity.large_root_sum

#check PolymerGas.Activity.layer_sum
#print PolymerGas.Activity.layer_sum
#print axioms PolymerGas.Activity.layer_sum

#check PolymerGas.Activity.by_size
#print PolymerGas.Activity.by_size
#print axioms PolymerGas.Activity.by_size

#check PolymerGas.Activity.supp_nonempty
#print PolymerGas.Activity.supp_nonempty
#print axioms PolymerGas.Activity.supp_nonempty

#check PolymerGas.Activity.local_exists
#print PolymerGas.Activity.local_exists
#print axioms PolymerGas.Activity.local_exists

#check PolymerGas.Activity.filling_local
#print PolymerGas.Activity.filling_local
#print axioms PolymerGas.Activity.filling_local

#check PolymerGas.Activity.filling_boundary
#print PolymerGas.Activity.filling_boundary
#print axioms PolymerGas.Activity.filling_boundary

#check PolymerGas.Activity.filling_hit
#print PolymerGas.Activity.filling_hit
#print axioms PolymerGas.Activity.filling_hit

#check PolymerGas.Activity.single_change
#print PolymerGas.Activity.single_change
#print axioms PolymerGas.Activity.single_change

#check PolymerGas.Activity.family_norm
#print PolymerGas.Activity.family_norm
#print axioms PolymerGas.Activity.family_norm

#check PolymerGas.Activity.marked_change
#print PolymerGas.Activity.marked_change
#print axioms PolymerGas.Activity.marked_change

#check PolymerGas.Activity.log_change
#print PolymerGas.Activity.log_change
#print axioms PolymerGas.Activity.log_change

#check PolymerGas.Activity.unpair_ne
#print PolymerGas.Activity.unpair_ne
#print axioms PolymerGas.Activity.unpair_ne

#check PolymerGas.Activity.swap_degree
#print PolymerGas.Activity.swap_degree
#print axioms PolymerGas.Activity.swap_degree

#check PolymerGas.Activity.unpair_filling
#print PolymerGas.Activity.unpair_filling
#print axioms PolymerGas.Activity.unpair_filling

#check PolymerGas.Activity.pairPhase_norm
#print PolymerGas.Activity.pairPhase_norm
#print axioms PolymerGas.Activity.pairPhase_norm

#check PolymerGas.Activity.pairPhase_dual
#print PolymerGas.Activity.pairPhase_dual
#print axioms PolymerGas.Activity.pairPhase_dual

#check PolymerGas.Activity.phase_hit
#print PolymerGas.Activity.phase_hit
#print axioms PolymerGas.Activity.phase_hit

#check PolymerGas.Activity.reaches_electric
#print PolymerGas.Activity.reaches_electric
#print axioms PolymerGas.Activity.reaches_electric

#check PolymerGas.Activity.reaches_magnetic
#print PolymerGas.Activity.reaches_magnetic
#print axioms PolymerGas.Activity.reaches_magnetic

#check PolymerGas.Activity.separated_symm
#print PolymerGas.Activity.separated_symm
#print axioms PolymerGas.Activity.separated_symm

#check PolymerGas.Activity.separated_irrefl
#print PolymerGas.Activity.separated_irrefl
#print axioms PolymerGas.Activity.separated_irrefl

#check PolymerGas.Activity.rooted_kp
#print PolymerGas.Activity.rooted_kp
#print axioms PolymerGas.Activity.rooted_kp

#check PolymerGas.Activity.errorBound_zero
#print PolymerGas.Activity.errorBound_zero
#print axioms PolymerGas.Activity.errorBound_zero

#check PolymerGas.Activity.eventually_small
#print PolymerGas.Activity.eventually_small
#print axioms PolymerGas.Activity.eventually_small

#check PolymerGas.Activity.projected_control
#print PolymerGas.Activity.projected_control
#print axioms PolymerGas.Activity.projected_control

#check PolymerGas.Activity.small_mass
#print PolymerGas.Activity.small_mass
#print axioms PolymerGas.Activity.small_mass

#check PolymerGas.Activity.Span.refl
#print PolymerGas.Activity.Span.refl
#print axioms PolymerGas.Activity.Span.refl

#check PolymerGas.Activity.Span.symm
#print PolymerGas.Activity.Span.symm
#print axioms PolymerGas.Activity.Span.symm

#check PolymerGas.Activity.Span.mono
#print PolymerGas.Activity.Span.mono
#print axioms PolymerGas.Activity.Span.mono

#check PolymerGas.Activity.Span.trans
#print PolymerGas.Activity.Span.trans
#print axioms PolymerGas.Activity.Span.trans

#check PolymerGas.Activity.span_near
#print PolymerGas.Activity.span_near
#print axioms PolymerGas.Activity.span_near

#check PolymerGas.Activity.span_offsets
#print PolymerGas.Activity.span_offsets
#print axioms PolymerGas.Activity.span_offsets

#check PolymerGas.Activity.span_box
#print PolymerGas.Activity.span_box
#print axioms PolymerGas.Activity.span_box

#check PolymerGas.Activity.Close.symm
#print PolymerGas.Activity.Close.symm
#print axioms PolymerGas.Activity.Close.symm

#check PolymerGas.Activity.Close.mono
#print PolymerGas.Activity.Close.mono
#print axioms PolymerGas.Activity.Close.mono

#check PolymerGas.Activity.Close.trans
#print PolymerGas.Activity.Close.trans
#print axioms PolymerGas.Activity.Close.trans

#check PolymerGas.Activity.contact_close
#print PolymerGas.Activity.contact_close
#print axioms PolymerGas.Activity.contact_close

#check PolymerGas.Activity.cover_close
#print PolymerGas.Activity.cover_close
#print axioms PolymerGas.Activity.cover_close

#check PolymerGas.Activity.small_partition
#print PolymerGas.Activity.small_partition
#print axioms PolymerGas.Activity.small_partition

#check PolymerGas.Activity.suppression
#print PolymerGas.Activity.suppression
#print axioms PolymerGas.Activity.suppression

#check PolymerGas.Activity.multiplier_norm
#print PolymerGas.Activity.multiplier_norm
#print axioms PolymerGas.Activity.multiplier_norm

#check PolymerGas.Activity.exclude_reaches
#print PolymerGas.Activity.exclude_reaches
#print axioms PolymerGas.Activity.exclude_reaches

#check PolymerGas.Activity.test_electric
#print PolymerGas.Activity.test_electric
#print axioms PolymerGas.Activity.test_electric

#check PolymerGas.Activity.test_magnetic
#print PolymerGas.Activity.test_magnetic
#print axioms PolymerGas.Activity.test_magnetic

#check PolymerGas.Activity.ratio_bound
#print PolymerGas.Activity.ratio_bound
#print axioms PolymerGas.Activity.ratio_bound

#check PolymerGas.Activity.total_layer
#print PolymerGas.Activity.total_layer
#print axioms PolymerGas.Activity.total_layer

#check PolymerGas.Activity.total_mass
#print PolymerGas.Activity.total_mass
#print axioms PolymerGas.Activity.total_mass

#check PolymerGas.Activity.electricZ_eq
#print PolymerGas.Activity.electricZ_eq
#print axioms PolymerGas.Activity.electricZ_eq

#check PolymerGas.Activity.magneticZ_eq
#print PolymerGas.Activity.magneticZ_eq
#print axioms PolymerGas.Activity.magneticZ_eq

#check PolymerGas.Activity.site_volume
#print PolymerGas.Activity.site_volume
#print axioms PolymerGas.Activity.site_volume

#check PolymerGas.Activity.owner_vertex
#print PolymerGas.Activity.owner_vertex
#print axioms PolymerGas.Activity.owner_vertex

#check PolymerGas.Activity.window_vertex
#print PolymerGas.Activity.window_vertex
#print axioms PolymerGas.Activity.window_vertex

#check PolymerGas.Activity.window_fine
#print PolymerGas.Activity.window_fine
#print axioms PolymerGas.Activity.window_fine

#check PolymerGas.Activity.zone_address
#print PolymerGas.Activity.zone_address
#print axioms PolymerGas.Activity.zone_address

#check PolymerGas.Activity.zone_span
#print PolymerGas.Activity.zone_span
#print axioms PolymerGas.Activity.zone_span

#check PolymerGas.Activity.Bounds.log_bound
#print PolymerGas.Activity.Bounds.log_bound
#print axioms PolymerGas.Activity.Bounds.log_bound

#check PolymerGas.Activity.Bounds.corrected_bound
#print PolymerGas.Activity.Bounds.corrected_bound
#print axioms PolymerGas.Activity.Bounds.corrected_bound

example : Fintype.card (Cubical.Site 1 1 0 1) ≤ 2^1 * 1^1 * 1 :=
  site_volume 1 1 1 0

example (i : ZMod 3) :
    let I : Segment 3 := ⟨1, 0, by norm_num⟩
    I.vertex i → I.edge i ∨ i = I.start + (I.width : ZMod 3) := by
  intro I hi
  exact vertex_or_end I i hi

example (s : Finset ℕ) :
    ∑ i ∈ s, (0 : ℝ) ^ i ≤ (0 : ℝ) ^ 0 / (1 - 0) := by
  exact geometric_cut (q := 0) (by norm_num) (by norm_num) 0 s (by omega)

/- A signed displacement may cross the seam, even on a short circle. -/
example : Span 1 (0 : ZMod 3) 2 := ⟨-1,by norm_num,by norm_num,by decide⟩

example : Span 1 (2 : ZMod 3) 0 :=
  Span.symm ⟨-1,by norm_num,by norm_num,by decide⟩

example : InWindow (⟨0,1,by decide⟩ : Segment 4) 3 :=
  ⟨-1,by norm_num,by norm_num,by decide⟩

example (T : TimeBlocks 7 3) (i : ZMod 7) (I : Segment 3)
    (hi : (T.fine true I).vertex i) : InWindow I (T.owner i) :=
  window_fine T true I i hi

example (U : Finset (Site 4 2 1 1)) :
    (candidates 1 1 U).card ≤ U.card * (2^4 * 24^5) := candidates_card 1 1 U

example : candidates 1 0 (∅ : Finset (Site 4 3 1 1)) = ∅ := by simp [candidates]

example (T : TimeBlocks 5 1) (x : Electric T 4 4 8 0) : False := by
  have hn := Finset.card_pos.mpr (supp_nonempty x)
  have hl : 8 * (supp x).card < 8 := x.property.2.2.2
  omega

/- Repeated occurrences are excluded by the diagonal factor. -/
example (T : TimeBlocks 7 3) (x : Electric T 4 4 32 0) :
    pairKernel (p := 0) (q := 0) (D := 4) (by decide) (by decide) T 4 32 (.inl x) (.inl x)
      = -1 := by
  simp [pairKernel,Gas.zeta,separated_irrefl]

example (T : TimeBlocks 5 1) (i : Labels T 4 4 32 0 0) :
    familyMultiplier (p := 0) (q := 0) (D := 4) (by decide) (by decide) (by decide) ∅ i = 1 :=
  Finset.prod_empty

example (T : TimeBlocks 5 1) (x : Electric T 4 4 32 0) (y : Magnetic T 4 4 32 0) :
    testPhaseM (by decide) (by decide) x.val y = pairPhase (by decide) (by decide) x y :=
  (pairPhase_dual _ _ (by decide) x y).symm

/- The odd-dimensional and even-dimensional vertical conventions. -/
example (t : ℝ) (T : TimeBlocks 7 3) (y : Magnetic T 4 5 32 1)
    (K : (torus (ZMod 4) 5 32).cell (0+1+1+1) → ℝ)
    (g : (torus (ZMod 4) 5 32).cell (0+1+1) → ZMod 4 → ℂ) :
    magneticZ (p := 0) (by decide) (fun _ => t) (fun _ => t) K g 2 y =
      traceM (k := 0) (by decide) t K g y := magneticZ_eq (k := 0) _ _ _ _ y

example (t : ℝ) (T : TimeBlocks 7 3) (y : Magnetic T 4 4 32 0)
    (K : (torus (ZMod 4) 4 32).cell (0+1+1+1) → ℝ)
    (g : (torus (ZMod 4) 4 32).cell (0+1+1) → ZMod 4 → ℂ) :
    magneticZ (p := 0) (by decide) (fun _ => t) (fun _ => t) K g 2 y =
      traceM (k := 0) (by decide) t K g y := magneticZ_eq (k := 0) _ _ _ _ y

/- Extract the n = 0 tail for the full small-label type at composite modulus. -/
set_option maxHeartbeats 600000 in
example {L M m : ℕ} [NeZero L] [NeZero M] [NeZero m] {ε β J s : ℝ}
    (hr : Extended 4 4 2 ε J β s) (hm : m = ⌊β / duration ε J⌋₊) (hM : m ≤ M)
    (f g : (torus (ZMod 4) 4 L).cell (0+1+1) → ZMod 4 → ℂ)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod 4), (‖g c j‖ + ‖f c j‖) ≤ s) :
    let T := TimeBlocks.balanced M m hM
    let K := pairKernel (D := 4) (p := 0) (q := 0) (by decide) (by decide) T 4 L
    let z : Labels T 4 4 L 0 0 → ℂ := Sum.elim
      (traceE (k := 0) (β/M) (fun _ => J) f)
      (traceM (k := 0) (q := 0) (by decide) (β/M) (fun _ => J) g)
    ∑' n, Cluster.tailTerm K z (Sum.elim siteSize siteSize) 0 n ≤ 32 * (L:ℝ)^4 * m := by
  have he := cluster_bounds (k := 0) (q := 0) (by decide) (fun _ => J) (fun _ => J) f g hr
    hm hM (fun _ => le_rfl) (fun _ => le_rfl) hf hg hs
  have ht := (he.2.2.2.2.2 0).2
  norm_num only [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one,show (2:ℝ)^(4+1) = 32 by norm_num] at ht
  exact ht

/- A whole-circle window, including a vertical label in the incoming convention. -/
example (T : TimeBlocks 7 3) (B : Box 4 32) (hw : ∀ j, (B j).width = 4)
    (x : Spacetime.Cell (dualGrid (ZMod 4) 4 32) 2 7)
    (y : Spacetime.Cell (dualGrid (ZMod 4) 4 32) 1 7)
    (hx : (orientedGrid (ZMod 4) 4 32).zone T true B none 2 x)
    (hy : (orientedGrid (ZMod 4) 4 32).zone T true B none 1 y) :
    Span 5 (block ((orientedGrid (ZMod 4) 4 32).address T true x))
      (block ((orientedGrid (ZMod 4) 4 32).address T true y)) :=
  (zone_span T true (orientedGrid (ZMod 4) 4 32) (n := 1) (W := none) hw (by decide) hx hy).1

/- A concrete threshold point, with no free hypotheses on sources, time or temperature. -/
set_option maxHeartbeats 600000 in
example {L : ℕ} [NeZero L] :
    let T := TimeBlocks.balanced 1 1 le_rfl
    let τ := duration (threshold 4 / 4) 1
    let z : Labels T 4 4 L 0 0 → ℂ := Sum.elim
      (traceE (k := 0) τ (fun _ => 1) (fun _ _ => 0))
      (traceM (k := 0) (q := 0) (by decide) τ (fun _ => 1) (fun _ _ => 0))
    Bounds (pairKernel (D := 4) (p := 0) (q := 0) (by decide) (by decide) T 4 L)
      z (Sum.elim siteSize siteSize) 4 L 1 := by
  have hp : 0 < threshold 4 := by unfold threshold; positivity
  have hr : Extended 4 4 2 (threshold 4 / 4) 1 (duration (threshold 4 / 4) 1) 0 := by
    refine ⟨⟨by decide,by decide⟩,by norm_num,le_rfl,⟨by positivity,by push_cast; linarith⟩,
      le_rfl,?_⟩
    rw [mul_zero,Real.exp_zero,sub_self]
    unfold budget
    norm_num
    positivity
  have hm : 1 = ⌊duration (threshold 4 / 4) 1 / duration (threshold 4 / 4) 1⌋₊ := by
    rw [div_self hr.duration_pos.ne',Nat.floor_one]
  have hb := cluster_bounds (L := L) (k := 0) (q := 0) (by decide) (fun _ => 1) (fun _ => 1)
    (fun _ _ => 0) (fun _ _ => 0) hr hm le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) (fun _ => rfl) (by simp)
  simp only [Nat.cast_one,div_one] at hb
  exact hb

end
