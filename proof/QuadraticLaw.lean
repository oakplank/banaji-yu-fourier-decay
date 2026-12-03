import QuadraticWords
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal
noncomputable section
namespace CantorTransfers.Quadratic

abbrev Code := ℕ → Fin 3
def letter : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure
instance : IsProbabilityMeasure letter := by unfold letter; infer_instance
def law : Measure Code := Measure.infinitePi fun _ => letter
instance : IsProbabilityMeasure law := by unfold law; infer_instance
def liftDigit (d : Fin 3) : Fin 8 := ⟨d.val, by omega⟩
def signedDigit (d : Fin 3) : ℤ := (d.val:ℤ)-1
def point (w : Code) := Real.ofDigits (fun j => liftDigit (w j)) - 1/7
def tail (w : Code) (j : ℕ) := w (j+1)

theorem point_cont : Continuous point := (Real.continuous_ofDigits.comp (continuous_pi fun j =>
  (continuous_of_discreteTopology : Continuous liftDigit).comp (continuous_apply j))).sub continuous_const

theorem point_hull (w : Code) : hull (point w) := by
  let digits := fun j => liftDigit (w j)
  let top : ℕ → Fin 8 := fun _ => 7
  have hle : (7:ℝ)*Real.ofDigits digits ≤ 2*Real.ofDigits top := by
    unfold Real.ofDigits
    rw [←tsum_mul_left,←tsum_mul_left]
    apply Summable.tsum_mono (Real.summable_ofDigitsTerm.mul_left _) (Real.summable_ofDigitsTerm.mul_left _)
    intro i
    change 7*((((w i).val:ℝ))*(8^(i+1):ℝ)⁻¹) ≤ 2*(7*(8^(i+1):ℝ)⁻¹)
    have h : ((w i).val:ℝ) ≤ 2 := by exact_mod_cast (by omega : (w i).val ≤ 2)
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (8^(i+1):ℝ)⁻¹)]
  have ht := Real.ofDigits_le_one top
  have hn := Real.ofDigits_nonneg digits
  change |Real.ofDigits digits-1/7| ≤ 1/7
  rw [abs_le]
  constructor <;> linarith

theorem point_head (w : Code) : point w=child (signedDigit (w 0)) (point (tail w)) := by
  unfold point child
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun i => liftDigit (w i)) 1]
  simp only [sum_range_one,Real.ofDigitsTerm,zero_add,pow_one,Nat.cast_ofNat]
  unfold signedDigit liftDigit tail
  push_cast
  ring

private theorem split_law : law.map (fun w => (w 0,tail w)) = letter.prod law := by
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

private theorem compact_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] [MeasurableSpace α] [BorelSpace α] {m : Measure α} [IsFiniteMeasure m]
    {f : α → ℝ} (h : Continuous f) : Integrable f m := by
  simpa only [integrableOn_univ] using h.continuousOn.integrableOn_compact
    (μ := m) (K := Set.univ) isCompact_univ

private theorem integral_step (h : ℝ → ℝ) (hc : Continuous h) :
    (∫ w, h (point w) ∂law) = ∫ w, step h (point w) ∂law := by
  let F : Fin 3 × Code → ℝ := fun z => h (child (signedDigit z.1) (point z.2))
  have hd : Continuous (fun d : Fin 3 => ((signedDigit d:ℤ):ℝ)) := continuous_of_discreteTopology
  have hF : Continuous F := hc.comp ((hd.comp continuous_fst).add (point_cont.comp continuous_snd) |>.div_const _)
  have ms : Measurable (fun w : Code => (w 0,tail w)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply (j+1))
  calc
    _ = ∫ w, F (w 0,tail w) ∂law := integral_congr_ae (ae_of_all _ fun w => congrArg h (point_head w))
    _ = ∫ z, F z ∂letter.prod law := by rw [← split_law,integral_map ms.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ w, ∫ d, F (d,w) ∂letter ∂law := integral_prod_symm _ (compact_integrable hF)
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      change (∫ d, F (d,w) ∂letter) = step h (point w)
      have hsing (d : Fin 3) : letter.real {d} = 1/3 := by
        simp [Measure.real,letter,PMF.uniformOfFintype_apply]
      rw [integral_fintype (compact_integrable (continuous_of_discreteTopology : Continuous (fun d => F (d,w))))]
      simp only [hsing,smul_eq_mul,Fin.sum_univ_three]
      change _ = (h (child (-1) (point w))+h (child 0 (point w))+h (child 1 (point w)))/3
      have hd0 : signedDigit 0 = -1 := by decide
      have hd1 : signedDigit 1 = 0 := by decide
      have hd2 : signedDigit 2 = 1 := by decide
      simp only [F,hd0,hd1,hd2]
      ring

private lemma step_cont {h : ℝ → ℝ} (hc : Continuous h) : Continuous (step h) := by
  unfold step child
  fun_prop

private lemma words_cont (n : ℕ) {h : ℝ → ℝ} (hc : Continuous h) : Continuous (words n h) := by
  induction n with
  | zero => exact hc
  | succ n ih => rw [words_next]; exact step_cont ih

private lemma integral_iterate (n : ℕ) {h : ℝ → ℝ} (hc : Continuous h) :
    (∫ w, h (point w) ∂law) = ∫ w, words n h (point w) ∂law := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words_next]; exact ih.trans (integral_step _ (words_cont _ hc))

def squareImage : Measure ℝ := law.map (fun w => point w+(point w)^2)

theorem actual_quadratic_cosine (n : ℕ) :
    1/2*(4/9:ℝ)^n ≤ ∫ v, cos (2*π*((64:ℝ)^n)*v) ∂squareImage := by
  let h : ℝ → ℝ := fun x => wave (64^n*(x+x^2))
  have hc : Continuous h := by unfold h wave; fun_prop
  have hm : Measurable (fun w : Code => point w+(point w)^2) :=
    point_cont.measurable.add (point_cont.measurable.pow_const 2)
  rw [squareImage, integral_map hm.aemeasurable (by fun_prop)]
  have he : (fun w => cos (2*π*(64:ℝ)^n*(point w+(point w)^2))) = fun w => h (point w) := by
    funext w; unfold h wave; congr 1; ring
  rw [he,integral_iterate (n+n) hc]
  calc
    _ = ∫ _w : Code, 1/2*(4/9:ℝ)^n ∂law := by simp
    _ ≤ _ := integral_mono (integrable_const _)
      (compact_integrable ((words_cont _ hc).comp point_cont))
      (fun w => physical_quadratic_words n _ (point_hull w))

instance : IsProbabilityMeasure squareImage := Measure.isProbabilityMeasure_map
  (show Measurable (fun w : Code => point w+(point w)^2) from
    point_cont.measurable.add (point_cont.measurable.pow_const 2)).aemeasurable

/-- The actual characteristic function, in mathlib's angular-frequency convention. -/
theorem actual_quadratic_fourier (n : ℕ) :
    1/2*(4/9:ℝ)^n ≤ ‖charFun squareImage (2*π*64^n)‖ := by
  let t : ℝ := 2*π*64^n
  let G : ℝ → ℂ := fun x => Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
  have hG : Integrable G squareImage := by
    apply Integrable.of_bound (C:=1)
    · exact (show Continuous G by unfold G; fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun x => by simp [G,Complex.norm_exp]
  have hreal : (charFun squareImage t).re = ∫ x, cos (t*x) ∂squareImage := by
    rw [charFun_apply_real]
    change (∫ x, G x ∂squareImage).re = _
    calc
      _ = ∫ x, (G x).re ∂squareImage := (integral_re hG).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun x => by simp [G,Complex.exp_re])
  calc
    _ ≤ ∫ x, cos (t*x) ∂squareImage := actual_quadratic_cosine n
    _ = (charFun squareImage t).re := hreal.symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- A Fourier bound of order frequency^(-1/4) would make this sequence bounded. -/
theorem fourth_power_unbounded : Filter.Tendsto
    (fun n : ℕ => (64:ℝ)^n*‖charFun squareImage (2*π*64^n)‖^4)
    Filter.atTop Filter.atTop := by
  have hg := Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 1/16)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (64:ℝ)*(4/9)^4))
  apply Filter.tendsto_atTop_mono _ hg
  intro n
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/2*(4/9:ℝ)^n) (actual_quadratic_fourier n) 4
  calc
    _ = (64:ℝ)^n*(1/2*(4/9:ℝ)^n)^4 := by
      simp only [mul_pow, ←pow_mul]
      rw [Nat.mul_comm 4 n]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

#print axioms point_head
#print axioms split_law
#print axioms actual_quadratic_cosine
#print axioms actual_quadratic_fourier
#print axioms fourth_power_unbounded
end CantorTransfers.Quadratic
