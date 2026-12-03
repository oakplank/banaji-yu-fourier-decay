import QuadraticLaw
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

noncomputable section
namespace CantorTransfers.Quadratic

def branch (i : Fin 3) : ℝ → ℝ := child (signedDigit i)

theorem branch_affine (i : Fin 3) (x : ℝ) :
    branch i x = (1/8)*x + (signedDigit i : ℝ)/8 := by unfold branch child; ring

theorem no_common_fixed_point : ¬ ∃ x, ∀ i, branch i x = x := by
  rintro ⟨x,h⟩
  have a := h 0
  have b := h 2
  norm_num [branch, child, signedDigit] at a b
  linarith

/-- On the infinite product, the initial letter and the shifted sequence are independent.
This is the archived argument, stated here so the measure identity can use it. -/
private theorem head_tail_product : law.map (fun w => (w 0,tail w)) = letter.prod law := by
  let V := fun j : ℕ => MeasurableSpace.comap (fun w : Code => w j) inferInstance
  let W := fun (I : Set ℕ) => ⨆ j ∈ I, V j
  let I : Set ℕ := {0}
  have vm (j : ℕ) : V j ≤ (inferInstance : MeasurableSpace Code) := (measurable_pi_apply j).comap_le
  have cm (J : Set ℕ) (j : ℕ) (hj : j ∈ J) : Measurable[W J] (fun w : Code => w j) :=
    Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have m0 := cm I 0 (by simp [I])
  have mt : Measurable[W Iᶜ] tail := by
    let inst : MeasurableSpace Code := W Iᶜ
    exact measurable_pi_lambda _ fun j => cm Iᶜ (j+1) (by simp [I])
  have mt' : Measurable tail := measurable_pi_lambda _ fun j => measurable_pi_apply (j+1)
  have ii : iIndep V law := (iIndepFun_infinitePi (P := fun _ : ℕ => letter)
    (X := fun _ x => x) (fun _ => measurable_id))
  have ind : IndepFun (fun w : Code => w 0) tail law := indep_of_indep_of_le
    (indep_iSup_of_disjoint vm ii disjoint_compl_right) m0.comap_le mt.comap_le
  rw [ind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable mt'.aemeasurable]
  have ht : law.map tail=law := Measure.map_infinitePi_infinitePi_of_inj
    (f := fun j : ℕ => j+1) (P := fun _ : ℕ => letter)
    (by intro i j h; exact Nat.add_right_cancel h)
  rw [ht]
  exact congrArg (fun m => m.prod law) (Measure.infinitePi_map_eval (fun _ : ℕ => letter) 0)

theorem stationary_input :
    law.map point = ∑ i : Fin 3, (1/3 : ℝ≥0∞) • (law.map point).map (branch i) := by
  let F (z : Fin 3 × Code) := branch z.1 (point z.2)
  have hd : Measurable (fun d : Fin 3 => (signedDigit d : ℝ)) := Measurable.of_discrete
  have hF : Measurable F := ((hd.comp measurable_fst).add
    (point_cont.measurable.comp measurable_snd)).div_const _
  have hb (i : Fin 3) : Measurable (branch i) :=
    (measurable_const.add measurable_id).div_const _
  have hm : Measurable (fun w : Code => (w 0,tail w)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (j+1))
  have hp : point = F ∘ (fun w : Code => (w 0,tail w)) := funext point_head
  calc
    _ = (letter.prod law).map F := by
      rw [← head_tail_product, Measure.map_map hF hm, hp]
    _ = _ := by
      ext A hA
      rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), lintegral_fintype,
        Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hb i) hA,
        Measure.map_apply point_cont.measurable ((hb i) hA)]
      have hw : letter ({i} : Set (Fin 3)) = (1/3 : ℝ≥0∞) := by
        simp [letter, PMF.uniformOfFintype_apply]
      rw [hw, mul_comm]
      rfl

def quadratic (x : ℝ) : ℝ := x+x^2

def graphCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x / (1 + (deriv f x)^2) ^ (3/2 : ℝ)

theorem quadratic_smooth : ContDiff ℝ 2 quadratic := by unfold quadratic; fun_prop

theorem quadratic_curvature (x : ℝ) : 0 < graphCurvature quadratic x := by
  have d : deriv quadratic = fun y => 1 + 2*y := by
    funext y
    have hy : HasDerivAt quadratic (1+(2:ℝ)*y^(2-1:ℕ)) y :=
      (hasDerivAt_id y).add (hasDerivAt_pow 2 y)
    simpa only [Nat.reduceSub, pow_one] using hy.deriv
  have dd : deriv (deriv quadratic) x = 2 := by
    rw [d]
    simp
  unfold graphCurvature
  rw [dd]
  positivity

theorem mapped_input : (law.map point).map quadratic = squareImage :=
  Measure.map_map (by unfold quadratic; fun_prop) point_cont.measurable

/-- The paper uses exp(-2πiξx); mathlib's characteristic function uses exp(itx). -/
def paperFourier (μ : Measure ℝ) (ξ : ℝ) : ℂ := charFun μ (-(2*π)*ξ)

theorem image_norm (ξ : ℝ) :
    ‖paperFourier ((law.map point).map quadratic) ξ‖ = ‖charFun squareImage (2*π*ξ)‖ := by
  rw [mapped_input, paperFourier, neg_mul, charFun_neg]
  simp

theorem image_unbounded : Tendsto (fun n : ℕ =>
    (64:ℝ)^n * ‖paperFourier ((law.map point).map quadratic) (64^n)‖^4) atTop atTop := by
  simpa only [image_norm] using fourth_power_unbounded

theorem no_quarter_decay :
    ¬ ∃ C > (0:ℝ), ∀ ξ : ℝ, ξ ≠ 0 →
      ‖paperFourier ((law.map point).map quadratic) ξ‖ ≤ C*|ξ|^(-(1/4:ℝ)) := by
  rintro ⟨C,hC,bound⟩
  obtain ⟨n,hn⟩ := (image_unbounded.eventually_gt_atTop (C^4)).exists
  let R : ℝ := 64^n
  have hR : 0 < R := by dsimp [R]; positivity
  have h := bound R hR.ne'
  rw [abs_of_pos hR] at h
  have hfour := pow_le_pow_left₀ (norm_nonneg _) h 4
  have he : (R^(-(1/4:ℝ)))^4 = R⁻¹ := by
    rw [← Real.rpow_mul_natCast hR.le, show -(1/4:ℝ)*(4:ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [mul_pow, he] at hfour
  change C^4 < R * ‖paperFourier ((law.map point).map quadratic) R‖^4 at hn
  have hm := mul_le_mul_of_nonneg_left hfour hR.le
  have cancel : R*(C^4*R⁻¹) = C^4 := by field_simp
  exact (not_lt_of_ge (hm.trans_eq cancel)) hn

#print axioms stationary_input
#print axioms quadratic_curvature
#print axioms no_quarter_decay
end CantorTransfers.Quadratic
