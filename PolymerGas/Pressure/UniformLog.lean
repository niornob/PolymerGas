import PolymerGas.Pressure.LogSeries
import PolymerGas.Pressure.JoinSeries

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster
open scoped Classical
noncomputable section

variable {E : Type} {S : LogSeries E} {U : Set E} {v : ℂ} {P : E → ℂ}

theorem absolute_log {δ B : ℝ} (hd : 0 < δ)
    (hc : ∀ x ∈ U, ∀ n : ℕ, S.mass x n ≤ B * Real.exp (-δ)^n)
    (hr : ∀ x ∈ U, ‖S.correction x‖ ≤ 1/2)
    (he : ∀ x ∈ U, v * P x = S.reference x +
      ((∑' n, S.connected x n) + Complex.log (1 + S.correction x))) :
    AbsoluteLog S U v P δ B := by
  let a := fun n : ℕ => B * Real.exp (-δ)^n
  let b := fun n : ℕ => (1/2 : ℝ)^n
  have ha : Summable a := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left B
  have hb : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (Sum.elim a b) := Summable.sum _ ha hb
  have bound (i : ℕ ⊕ ℕ) (x : E) (hx : x ∈ U) : ‖S.term x i‖ ≤ Sum.elim a b i := by
    cases i with
    | inl n => exact (S.dominates x n).trans (hc x hx n)
    | inr n => exact log_term_geometric (hr x hx) n
  have hj (x : E) (hx : x ∈ U) :
      HasSum (S.term x) (v * P x - S.reference x) ∧ Summable (fun i => ‖S.term x i‖) := by
    rw [he x hx,add_sub_cancel_left]
    have hn : Summable (fun n => ‖S.connected x n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (S.dominates x n).trans (hc x hx n)) ha
    have hl := large_log (hr x hx)
    exact join_series hn.of_norm.hasSum hl.1 hn hl.2.1
  have hm (x : E) (hx : x ∈ U) : Summable (S.mass x) :=
    Summable.of_nonneg_of_le (fun n => (norm_nonneg _).trans (S.dominates x n)) (hc x hx) ha
  refine ⟨hc,hm,hr,fun x hx => (hj x hx).2,fun x hx => (hj x hx).1,?_,?_⟩
  · exact (tendstoUniformlyOn_tsum (f := fun i x => S.term x i) hsum bound).congr_right
      (fun x hx => (hj x hx).1.tsum_eq)
  · exact tendstoUniformlyOn_tsum hsum (fun i x hx => by simpa using bound i x hx)

def LogSeries.pull {F : Type} (s : LogSeries E) (f : F → E) : LogSeries F :=
  ⟨s.reference ∘ f,s.connected ∘ f,s.mass ∘ f,fun _ => s.dominates _,s.correction ∘ f⟩

theorem AbsoluteLog.pull {F : Type} {f : F → E} {V : Set F} {δ B : ℝ} (h : AbsoluteLog S U v P δ B)
    (hf : Set.MapsTo f V U) : AbsoluteLog (S.pull f) V v (P ∘ f) δ B :=
  ⟨fun _ hx => h.rate _ (hf hx),fun _ hx => h.tuples _ (hf hx),
    fun _ hx => h.small _ (hf hx),fun _ hx => h.absolute _ (hf hx),
    fun _ hx => h.value _ (hf hx),(h.uniform.comp f).mono hf,
    (h.uniformAbs.comp f).mono hf⟩

end
end PolymerGas.Pressure
