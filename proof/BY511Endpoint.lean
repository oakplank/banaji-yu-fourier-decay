import BY511Regular
import BY511Model
import BY511FourierTools

open MeasureTheory ProbabilityTheory Real Metric Set Filter
open scoped ENNReal Topology

noncomputable section
namespace CantorTransfers.Quadratic

/-- Two independent points are within r with probability at least r^s/3. -/
private theorem pair_lower {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r^exponent/3 ≤ (BanajiYu.differenceLaw inputLaw).real (ball 0 r) := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
  rw [BanajiYu.differenceLaw, Measure.map_apply (by fun_prop) isOpen_ball.measurableSet,
    Measure.prod_apply_symm ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2))
      isOpen_ball.measurableSet)]
  calc
    _ = ∫⁻ _ : ℝ, ENNReal.ofReal (r^exponent/3) ∂inputLaw := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [inputLaw.support_mem_ae] with x hx
      have h := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top inputLaw (ball x r))).2
        (input_ball_lower hx hr hr1)
      simpa [Metric.ball, Real.dist_eq] using h

/-- The p = 2 exponent in the authors' equation (2.1), computed in both directions. -/
theorem input_correlation : BanajiYu.lowerCorrelationDimension inputLaw = exponent := by
  have hs : 0 < exponent := by linarith [exponent_bounds.1]
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨t,hst,htκ⟩ := exists_between hlt
    obtain ⟨B,_,r₀,hr₀,hpair⟩ := BanajiYu.close_pair_growth_of_lt_correlationDimension inputLaw
      (hs.trans hst).le htκ
    have large := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hst)).eventually_gt_atTop (3*B)
    have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min 1 r₀) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one hr₀)
    obtain ⟨r,hr,hlarge⟩ := (small.and large).exists
    have h := (pair_lower hr.1 (hr.2.le.trans (min_le_left _ _))).trans
      (hpair r hr.1 (hr.2.le.trans (min_le_right _ _)))
    change 3*B < r^(exponent-t) at hlarge
    rw [Real.rpow_sub hr.1] at hlarge
    have hh := (lt_div_iff₀ (Real.rpow_pos_of_pos hr.1 t)).1 hlarge
    linarith
  · apply BanajiYu.lowerCorrelationDimension_ge_of_ball_growth inputLaw hs exponent_bounds.2.le
      (show (0:ℝ) ≤ 9 by norm_num)
    intro x r hr
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      (input_ball_upper x r hr)

/-- The orthogonal part on the real line is the sign of the slope. -/
def orientation (i : Fin 3) : ℝ :=
  (branch i 1 - branch i 0) / |branch i 1 - branch i 0|

private theorem rotation_products (n : ℕ) :
    Set.range (fun w : Fin n → Fin 3 => ∏ j, orientation (w j)) = {(1:ℝ)} := by
  have h (i : Fin 3) : branch i 1 - branch i 0 = 1/8 := by rw [branch_affine, branch_affine]; ring
  have ho (i : Fin 3) : orientation i = 1 := by unfold orientation; rw [h]; norm_num
  simp only [ho, Finset.prod_const_one, Set.range_const]

/-- A scalar instance of Theorem 1.1 and the negation of the rate in Question 5.11.
The same μ and f occur in every field. No regularity or dimension assumption is supplied. -/
structure Question511Witness (μ : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  weights : (∑ _i : Fin 3, (1/3:ℝ)) = 1
  ratio : 0 < (1/8:ℝ) ∧ (1/8:ℝ) < 1
  similarities : ∀ i x, branch i x = (1/8)*x + (signedDigit i : ℝ)/8
  noCommonFixedPoint : ¬ ∃ x, ∀ i, branch i x = x
  nonexpanding : ∀ n : ℕ, Set.range (fun w : Fin n → Fin 3 => ∏ j, orientation (w j)) = {(1:ℝ)}
  stationary : μ = ∑ i : Fin 3, (1/3 : ℝ≥0∞) • μ.map (branch i)
  regular : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r < 1 →
    r^s/9 ≤ μ.real (ball x r) ∧ μ.real (ball x r) ≤ 9*r^s
  correlation : BanajiYu.lowerCorrelationDimension μ = s
  threshold : 1/2 < BanajiYu.lowerCorrelationDimension μ
  smooth : ContDiff ℝ 2 f
  curvature : ∀ x : ℝ, 0 < graphCurvature f x
  cosine : ∀ n : ℕ, (1/2)*(4/9:ℝ)^n ≤ ∫ x, cos (2*π*(64:ℝ)^n*x) ∂(μ.map f)
  divergent : Tendsto (fun n : ℕ => (64:ℝ)^n * ‖paperFourier (μ.map f) (64^n)‖^4) atTop atTop
  obstruction : ∃ ε > (0:ℝ), BanajiYu.lowerCorrelationDimension μ / 2 - ε = 1/4 ∧
    ¬ ∃ C > (0:ℝ), ∀ ξ : ℝ, ξ ≠ 0 → ‖paperFourier (μ.map f) ξ‖ ≤
      C*|ξ|^(-(BanajiYu.lowerCorrelationDimension μ / 2 - ε))

theorem question511_counterexample : Question511Witness inputLaw quadratic (Real.logb 8 3) where
  probability := inferInstance
  weights := by norm_num
  ratio := by norm_num
  similarities := branch_affine
  noCommonFixedPoint := no_common_fixed_point
  nonexpanding := rotation_products
  stationary := stationary_input
  regular := by
    intro x hx r hr hr1
    refine ⟨?_, input_ball_upper x r hr⟩
    change r^exponent/9 ≤ _
    linarith [input_ball_lower hx hr hr1.le, Real.rpow_pos_of_pos hr exponent]
  correlation := input_correlation
  threshold := input_correlation.symm ▸ exponent_bounds.1
  smooth := quadratic_smooth
  curvature := quadratic_curvature
  cosine := by
    intro n
    change _ ≤ ∫ x, cos (2*π*(64:ℝ)^n*x) ∂((law.map point).map quadratic)
    rw [mapped_input]
    exact actual_quadratic_cosine n
  divergent := image_unbounded
  obstruction := by
    rw [input_correlation]
    refine ⟨exponent/2-1/4, by linarith [exponent_bounds.1], by ring, ?_⟩
    rw [show exponent/2-(exponent/2-1/4) = 1/4 by ring]
    exact no_quarter_decay

#check question511_counterexample
#print axioms input_correlation
#print axioms question511_counterexample
end CantorTransfers.Quadratic
