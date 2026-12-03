import QuadraticLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal

noncomputable section
namespace CantorTransfers.Quadratic

def inputLaw : Measure ℝ := law.map point

instance : IsProbabilityMeasure inputLaw :=
  Measure.isProbabilityMeasure_map point_cont.measurable.aemeasurable

def exponent : ℝ := Real.logb 8 3

theorem exponent_bounds : 1/2 < exponent ∧ exponent < 1 := by
  unfold exponent
  constructor
  · apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 8) (by norm_num)).2
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · exact (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 8) (by norm_num)).2 (by norm_num)

theorem mass_scale (n : ℕ) : (((1/8:ℝ)^n) ^ exponent) = (1/3:ℝ)^n := by
  have h : (8:ℝ)^exponent = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/8:ℝ)), mul_comm,
    Real.rpow_mul (by norm_num : 0 ≤ (1/8:ℝ)), Real.rpow_natCast]
  simp only [one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 8), h]

private lemma heads_equal {w v : Code} (h : |point w - point v| < 1/16) : w 0 = v 0 := by
  have a := abs_le.mp (point_hull (tail w))
  have b := abs_le.mp (point_hull (tail v))
  rw [point_head w, point_head v] at h
  unfold child signedDigit at h
  push_cast at h
  rw [abs_lt] at h
  have h₁ : (w 0).val < (v 0).val + 1 := by
    exact_mod_cast (by linarith [a.1, b.2] : ((w 0).val : ℝ) < (v 0).val + 1)
  have h₂ : (v 0).val < (w 0).val + 1 := by
    exact_mod_cast (by linarith [a.2, b.1] : ((v 0).val : ℝ) < (w 0).val + 1)
  apply Fin.ext
  omega

/-- At half a grid spacing, the ball about a coded point selects exactly its prefix. -/
theorem prefix_ball (n : ℕ) (w v : Code) :
    |point w - point v| < (1/2)*(1/8:ℝ)^n ↔ ∀ j < n, w j = v j := by
  induction n generalizing w v with
  | zero =>
    have a := abs_le.mp (point_hull w)
    have b := abs_le.mp (point_hull v)
    simp only [pow_zero, mul_one, Nat.not_lt_zero, false_implies, implies_true, iff_true, abs_lt]
    constructor <;> linarith
  | succ n ih =>
    have scale_of (h₀ : w 0 = v 0) :
        |point w-point v| < (1/2)*(1/8:ℝ)^(n+1) ↔
        |point (tail w)-point (tail v)| < (1/2)*(1/8:ℝ)^n := by
      rw [point_head w, point_head v, h₀]
      unfold child
      rw [show ((signedDigit (v 0):ℝ)+point (tail w))/8 -
          ((signedDigit (v 0):ℝ)+point (tail v))/8 =
          (point (tail w)-point (tail v))/8 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<8),
          pow_succ]
      constructor <;> intro h <;> linarith
    constructor
    · intro h
      have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) ≤ 1) (n := n)
      have h₀ : w 0 = v 0 := heads_equal (by rw [pow_succ] at h; linarith)
      intro j hj
      cases j with
      | zero => exact h₀
      | succ j => exact (ih _ _).1 ((scale_of h₀).1 h) j (by omega)
    · intro h
      apply (scale_of (h 0 (by omega))).2
      exact (ih _ _).2 (fun j hj => h (j+1) (by omega))

private lemma input_ball_preimage (x r : ℝ) :
    inputLaw.real (ball x r) = law.real (point ⁻¹' ball x r) := by
  rw [measureReal_def, inputLaw, Measure.map_apply point_cont.measurable isOpen_ball.measurableSet]
  rfl

theorem centered_grid_mass (v : Code) (n : ℕ) :
    inputLaw.real (ball (point v) ((1/2)*(1/8:ℝ)^n)) = (1/3:ℝ)^n := by
  rw [input_ball_preimage]
  have hset : point ⁻¹' ball (point v) ((1/2)*(1/8:ℝ)^n) =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun j => {v j}) := by
    ext w
    simpa only [mem_preimage, mem_ball, Real.dist_eq, mem_pi, Finset.mem_coe,
      Finset.mem_range, mem_singleton_iff] using prefix_ball n w v
  have hsing (j : ℕ) : letter ({v j} : Set (Fin 3)) = (1/3 : ℝ≥0∞) := by
    simp [letter, PMF.uniformOfFintype_apply]
  rw [hset, measureReal_def, law, Measure.infinitePi_pi _ (by measurability)]
  simp [hsing, ENNReal.toReal_pow]

private lemma grid_upper (x : ℝ) (n : ℕ) :
    inputLaw.real (ball x ((1/8:ℝ)^(n+1))) ≤ (1/3:ℝ)^n := by
  by_cases h : ∃ w, point w ∈ ball x ((1/8:ℝ)^(n+1))
  · obtain ⟨v,hv⟩ := h
    rw [← centered_grid_mass v n, input_ball_preimage, input_ball_preimage]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    have hw' := mem_ball.mp hw
    have hv' := mem_ball.mp hv
    apply mem_ball.mpr
    have tri := dist_triangle_right (point w) (point v) x
    rw [pow_succ] at hw' hv'
    linarith [pow_pos (by norm_num : (0:ℝ)<1/8) n]
  · have he : point ⁻¹' ball x ((1/8:ℝ)^(n+1)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun w hw => h ⟨w, hw⟩)
    rw [input_ball_preimage, he, measureReal_empty]
    positivity

theorem input_ball_upper (x r : ℝ) (hr : 0 < r) :
    inputLaw.real (ball x r) ≤ 9*r^exponent := by
  have hs : 0 ≤ exponent := by linarith [exponent_bounds.1]
  have prob : inputLaw.real (ball x r) ≤ 1 := by simp
  by_cases h : r ≤ 1
  · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr h (by norm_num : (0:ℝ) < 1/8)
        (by norm_num : (1/8:ℝ)<1)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (1/8:ℝ)^(n+1)) hlo.le hs
    rw [mass_scale] at hp
    cases n with
    | zero => norm_num at hp; linarith
    | succ n =>
      have hb := (measureReal_mono (μ := inputLaw) (ball_subset_ball hhi (x := x))).trans (grid_upper x n)
      simp only [pow_succ] at hp
      linarith
  · have hpow := Real.one_le_rpow (le_of_not_ge h) hs
    linarith

private lemma support_coded : inputLaw.support ⊆ range point := by
  apply Measure.support_subset_of_isClosed (isCompact_range point_cont).isClosed
  rw [inputLaw]
  exact (ae_map_iff point_cont.measurable.aemeasurable (isCompact_range point_cont).isClosed.measurableSet).2
    (ae_of_all _ (fun w => mem_range_self w))

theorem input_ball_lower {x r : ℝ} (hx : x ∈ inputLaw.support) (hr : 0 < r) (hr1 : r ≤ 1) :
    r^exponent/3 ≤ inputLaw.real (ball x r) := by
  obtain ⟨v,rfl⟩ := support_coded hx
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr1 (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (1/8:ℝ)<1)
  have hp := Real.rpow_le_rpow hr.le hhi (show 0 ≤ exponent by linarith [exponent_bounds.1])
  rw [mass_scale] at hp
  have hsub : (1/2)*(1/8:ℝ)^(n+1) ≤ r := by linarith [pow_pos (by norm_num : (0:ℝ)<1/8) (n+1)]
  have hm := measureReal_mono (μ := inputLaw) (ball_subset_ball hsub (x := point v))
  rw [centered_grid_mass, pow_succ] at hm
  linarith

#print axioms centered_grid_mass
#print axioms input_ball_upper
#print axioms input_ball_lower
end CantorTransfers.Quadratic
