/-
Private replay of existing Fourier-band estimates for Banaji–Yu equation (2.1).
Proof excerpts come from ProductMeasures, FourierPairs, PairDimension and
FourierSmallBall in the earlier local Banaji–Yu formalization.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BanajiYu

/-- Equation (2.1) in Banaji–Yu with p = 2 in ambient dimension one.
Mathlib uses exp(itx), so -2πξ is the frequency for the paper's convention.
-/
noncomputable def lowerCorrelationDimension (μ : Measure ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ s < 1 ∧ ∃ C > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
    (∫ ξ in Metric.ball (0 : ℝ) R, ‖charFun μ (-(2*Real.pi)*ξ)‖ ^ 2) ≤ C*R^(1-s)}

/-- The distribution of the difference of two independent samples. -/
noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun p : ℝ × ℝ => p.1 - p.2)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (differenceLaw μ) := by
  unfold differenceLaw
  infer_instance

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (differenceLaw μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem charFun_differenceLaw (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (differenceLaw μ) t = (‖charFun μ t‖ ^ 2 : ℝ) := by
  calc
    charFun (differenceLaw μ) t = ∫ p : ℝ × ℝ,
        Complex.exp (t * p.1 * Complex.I) * Complex.exp ((-t) * p.2 * Complex.I)
          ∂μ.prod μ := by
      rw [charFun_apply_real, differenceLaw, integral_map (by fun_prop) (by fun_prop)]
      congr with p
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    _ = charFun μ t * charFun μ (-t) := by
      simpa only [charFun_apply_real, Complex.ofReal_neg] using
        (integral_prod_mul (μ := μ) (ν := μ)
          (fun x : ℝ => Complex.exp (t*x*Complex.I))
          (fun y : ℝ => Complex.exp ((-t)*y*Complex.I)))
    _ = _ := by rw [charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact band identity; the parameter c includes the paper's factor −2π. -/
theorem fourier_band_eq_sinc (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ t in Metric.ball (0 : ℝ) R, ‖charFun μ (c*t)‖ ^ 2) =
      2*R * ∫ z, Real.sinc (R*(c*z)) ∂differenceLaw μ := by
  have h := integral_charFun_Icc (μ := (differenceLaw μ).map (c * ·)) hR
  simp_rw [charFun_map_mul, charFun_differenceLaw] at h
  rw [intervalIntegral.integral_ofReal, integral_map (by fun_prop) (by fun_prop)] at h
  have hreal := congrArg Complex.re h
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self hR.le)]
  simpa using hreal

/-- For 0 ≤ s ≤ 1, the sinc kernel is bounded above by the inverse power.
We handle the value zero separately when integrating against a measure. -/
private theorem sinc_le_rpow_neg {y s : ℝ} (hy : y ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Real.sinc y ≤ |y| ^ (-s) := by
  by_cases h : |y| ≤ 1
  · exact (Real.sinc_le_one y).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hy) h (neg_nonpos.mpr hs))
  · calc
      Real.sinc y ≤ |y|⁻¹ := Real.sinc_le_inv_abs hy
      _ = |y| ^ (-(1 : ℝ)) := (Real.rpow_neg_one _).symm
      _ ≤ |y| ^ (-s) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)

/-- Finite s-energy away from the diagonal implies the Fourier band estimate.
The diagonal hypothesis matters because Lean assigns a finite value to 0^(-s). -/
theorem fourier_band_le_of_pair_energy (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c s R : ℝ} (hc : c ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 1) (hR : 0 < R)
    (hdiag : ∀ᵐ z ∂differenceLaw μ, z ≠ 0)
    (henergy : Integrable (fun z : ℝ => |z| ^ (-s)) (differenceLaw μ)) :
    (∫ t in Metric.ball (0 : ℝ) R, ‖charFun μ (c*t)‖ ^ 2) ≤
      (2 * |c| ^ (-s) * ∫ z, |z| ^ (-s) ∂differenceLaw μ) * R^(1-s) := by
  rw [fourier_band_eq_sinc μ c hR]
  have hkernel : Integrable (fun z : ℝ => Real.sinc (R*(c*z))) (differenceLaw μ) := by
    exact (integrable_const (1 : ℝ)).mono (by fun_prop)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one (R*(c*z)))
  have hle : (∫ z, Real.sinc (R*(c*z)) ∂differenceLaw μ) ≤
      (R^(-s) * |c|^(-s)) * ∫ z, |z|^(-s) ∂differenceLaw μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hkernel (henergy.const_mul _)
    filter_upwards [hdiag] with z hz
    have h := sinc_le_rpow_neg (mul_ne_zero hR.ne' (mul_ne_zero hc hz)) hs hs'
    simpa only [abs_mul, abs_of_pos hR, Real.mul_rpow hR.le (mul_nonneg (abs_nonneg c)
      (abs_nonneg z)), Real.mul_rpow (abs_nonneg c) (abs_nonneg z), mul_assoc] using h
  calc
    _ ≤ 2*R * ((R^(-s) * |c|^(-s)) * ∫ z, |z|^(-s) ∂differenceLaw μ) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]; ring

/-- A power bound for the mass of balls rules out an atom at the center. -/
theorem no_atom_of_ball_growth {ν : Measure ℝ} {a C d : ℝ} (hd : 0 < d)
    (hball : ∀ r > 0, ν (Metric.ball a r) ≤ ENNReal.ofReal (C*r^d)) :
    ν {a} = 0 := by
  have hlim : Filter.Tendsto (fun r : ℝ => ENNReal.ofReal (C*r^d))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (C*r^d)) := by
      exact ENNReal.continuous_ofReal.comp (by fun_prop (disch := positivity))
    simpa [Real.zero_rpow hd.ne'] using (hcont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans (hball r hr)

/-- A ball growth exponent strictly above s makes the inverse s-power integrable.
The layer-cake proof works for measures with arbitrary overlaps and no density. -/
theorem integrable_inverse_power_of_ball_growth {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s d C : ℝ} (hs : 0 < s) (hsd : s < d) (hC : 0 ≤ C)
    (hball : ∀ r > 0, ν (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^d)) :
    Integrable (fun z : ℝ => |z| ^ (-s)) ν := by
  let f (z : ℝ) := |z| ^ (-s)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hpos : 0 ≤ᵐ[ν] f := ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg z) _
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_lt ν hpos hf.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  let tail (t : ℝ) := ν {z | t < f z}
  apply (lintegral_union_le tail (Ioc 0 1) (Ioi 1)).trans_lt
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hbound := lintegral_mono (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (fun t => (measure_mono (subset_univ _) : tail t ≤ ν univ))
    apply hbound.trans_lt
    simp [lintegral_const, measure_lt_top]
  · have hexp : (-s)⁻¹ * d < -1 := by
      rw [inv_neg, neg_mul, neg_lt_neg_iff, ← div_eq_inv_mul]
      exact (one_lt_div hs).2 hsd
    have hi : IntegrableOn (fun t : ℝ => C*t^((-s)⁻¹ * d)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
    apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal ?_).1 hi.hasFiniteIntegral)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      calc
        tail t ≤ ν (Metric.ball 0 (t^(-s)⁻¹)) := by
          apply measure_mono
          intro z hz
          change t < |z|^(-s) at hz
          have hz0 : z ≠ 0 := by
            intro he
            simp [he, Real.zero_rpow (neg_ne_zero.mpr hs.ne')] at hz
            linarith
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact (Real.lt_rpow_inv_iff_of_neg (abs_pos.mpr hz0) ht0 (neg_lt_zero.mpr hs)).2 hz
        _ ≤ _ := by
          simpa only [← Real.rpow_mul ht0.le] using hball (t^(-s)⁻¹) (Real.rpow_pos_of_pos ht0 _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

/-- A bound for every input ball also bounds close pairs of independent samples. -/
theorem close_pairs_le_of_ball_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} {M : ℝ≥0∞} (h : ∀ x, μ (Metric.ball x r) ≤ M) :
    differenceLaw μ (Metric.ball 0 r) ≤ M := by
  rw [differenceLaw, Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet,
    Measure.prod_apply_symm ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2))
      Metric.isOpen_ball.measurableSet)]
  calc
    _ ≤ ∫⁻ _, M ∂μ := by
      apply lintegral_mono
      intro x
      simpa [Metric.ball, Real.dist_eq] using h x
    _ = M := by simp


/-- The small-pair exponent bounds the precise Fourier dimension used in (2.1).
No regularity of the original probability measure is assumed. -/
theorem lowerCorrelationDimension_ge_of_close_pairs
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 ≤ C)
    (hp : ∀ r > 0, differenceLaw μ (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^d)) :
    d ≤ lowerCorrelationDimension μ := by
  have hdiag : ∀ᵐ z ∂differenceLaw μ, z ≠ 0 := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using no_atom_of_ball_growth hd hp
  by_contra! hlt
  obtain ⟨s, hlow, hsd⟩ := exists_between (max_lt hlt hd)
  have hs : 0 < s := (le_max_right _ _).trans_lt hlow
  have hi := integrable_inverse_power_of_ball_growth hs hsd hC hp
  let c : ℝ := -(2*Real.pi)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let K := 2 * |c| ^ (-s) * ∫ z, |z| ^ (-s) ∂differenceLaw μ
  have hle : s ≤ lowerCorrelationDimension μ := by
    apply le_csSup (a := s)
    · exact ⟨1, fun t ht => ht.2.1.le⟩
    · refine ⟨hs.le, hsd.trans_le hd1, max K 1, zero_lt_one.trans_le (le_max_right _ _),
        1, zero_lt_one, ?_⟩
      intro R hR
      have h := fourier_band_le_of_pair_energy μ hc hs.le (hsd.trans_le hd1).le
        (zero_lt_one.trans_le hR) hdiag hi
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
  exact (not_lt_of_ge hle) ((le_max_left _ _).trans_lt hlow)

/-- A standard mass bound on the input supplies the required close-pair estimate. -/
theorem lowerCorrelationDimension_ge_of_ball_growth
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ x r, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^d)) :
    d ≤ lowerCorrelationDimension μ :=
  lowerCorrelationDimension_ge_of_close_pairs μ hd hd1 hC
    (fun r hr => close_pairs_le_of_ball_bound μ (fun x => hb x r hr))


/-- Interchange the sampling law and the frequency window. Both sides are
integrals of nonnegative functions, including for atomic input laws. -/
theorem two_copy_fourier_duality (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) :
    (∫ z, ‖charFun ν (t*z)‖^2 ∂differenceLaw μ) =
      ∫ z, ‖charFun μ (t*z)‖^2 ∂differenceLaw ν := by
  let f (x y : ℝ) : ℂ := Complex.exp ((t*x)*y*Complex.I)
  have hint : Integrable (Function.uncurry f) ((differenceLaw μ).prod (differenceLaw ν)) := by
    apply (integrable_const (1:ℝ)).mono
    · unfold f Function.uncurry; fun_prop
    · filter_upwards [] with p
      simp [f, Function.uncurry, Complex.norm_exp]
  have hcomm (x y : ℝ) : f x y = f y x := by unfold f; congr 1; ring
  have hinner (ξ : Measure ℝ) [IsFiniteMeasure ξ] (x : ℝ) :
      (∫ y, f x y ∂differenceLaw ξ) = (‖charFun ξ (t*x)‖^2 : ℝ) := by
    rw [← charFun_differenceLaw, charFun_apply_real]
    simp only [f, Complex.ofReal_mul]
  have h := integral_integral_swap (f := f) hint
  conv_rhs at h => arg 2; ext y; arg 2; ext x; rw [hcomm x y]
  simp_rw [hinner] at h
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal] using h

private noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

/-- The difference of two uniform unit-interval samples has density bounded
by one and is carried by the centered interval of radius one. -/
private theorem difference_unit_le :
    differenceLaw unitLaw ≤ (volume : Measure ℝ).restrict (Icc (-1) 1) := by
  have hle : differenceLaw unitLaw ≤ volume := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [differenceLaw, Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => p.1-p.2)) hs)]
    calc
      _ ≤ ∫⁻ _ : ℝ, volume s ∂unitLaw := by
        apply lintegral_mono
        intro y
        change unitLaw ((fun x : ℝ => x-y) ⁻¹' s) ≤ volume s
        have htr : volume ((fun x : ℝ => x-y) ⁻¹' s) = volume s := by
          simp only [sub_eq_add_neg, measure_preimage_add_right]
        exact (Measure.restrict_le_self _).trans_eq htr
      _ = _ := by simp
  have hfull : ∀ᵐ z ∂differenceLaw unitLaw, z ∈ Icc (-1:ℝ) 1 := by
    apply (ae_map_iff (f := fun p : ℝ × ℝ => p.1-p.2) (p := fun z : ℝ => z ∈ Icc (-1) 1)
      (by fun_prop) measurableSet_Icc).2
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1-p.2 ∈ Icc (-1) 1)
      ((measurable_fst.sub measurable_snd) measurableSet_Icc)).2
    have h : ∀ᵐ x ∂unitLaw, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h] with x hx
    filter_upwards [h] with y hy
    exact ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  calc
    _ = (differenceLaw unitLaw).restrict (Icc (-1) 1) := (Measure.restrict_eq_self_of_ae_mem hfull).symm
    _ ≤ _ := Measure.restrict_mono_measure hle _

/-- The Fourier integral on a single physical frequency band bounds the
probability of a close input pair at the inverse scale. -/
theorem close_pairs_le_rescaled_fourier_band :
    ∃ δ > (0:ℝ), ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ), t ≠ 0 →
      (differenceLaw μ).real (Metric.ball 0 (δ/|t|)) / 4 ≤
        ∫ z in Icc (-1:ℝ) 1, ‖charFun μ (t*z)‖^2 := by
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), (1:ℝ)/2 < ‖charFun unitLaw x‖ :=
    ((continuous_charFun (μ := unitLaw)).norm.tendsto 0).eventually_const_lt (by norm_num [Measure.real])
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro μ _ t ht
  let b := Metric.ball (0:ℝ) (δ/|t|)
  have hint : Integrable (fun z : ℝ => ‖charFun unitLaw (t*z)‖^2) (differenceLaw μ) := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards [] with z
    change |‖charFun unitLaw (t*z)‖^2| ≤ |(1:ℝ)|
    rw [abs_of_nonneg (sq_nonneg (‖charFun unitLaw (t*z)‖)), abs_one]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one (μ := unitLaw) (t*z))
  calc
    (differenceLaw μ).real b / 4 = ∫ _ in b, (1:ℝ)/4 ∂differenceLaw μ := by
      rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ z in b, ‖charFun unitLaw (t*z)‖^2 ∂differenceLaw μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn Metric.isOpen_ball.measurableSet
      intro z hz
      have hz' : |z| < δ/|t| := by simpa [b, Metric.mem_ball, Real.dist_eq] using hz
      have he : t*z ∈ Metric.ball 0 δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_mul, mul_comm] using (lt_div_iff₀ (abs_pos.mpr ht)).mp hz'
      have hn := hgood he
      change (1:ℝ)/2 < ‖charFun unitLaw (t*z)‖ at hn
      nlinarith [sq_nonneg (‖charFun unitLaw (t*z)‖-1/2)]
    _ ≤ ∫ z, ‖charFun unitLaw (t*z)‖^2 ∂differenceLaw μ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hint
    _ = ∫ z, ‖charFun μ (t*z)‖^2 ∂differenceLaw unitLaw := two_copy_fourier_duality μ unitLaw t
    _ ≤ _ := integral_mono_measure difference_unit_le (ae_of_all _ fun _ => sq_nonneg _)
      ((((continuous_charFun (μ := μ)).comp (continuous_const.mul continuous_id)).norm).pow 2).integrableOn_Icc

#print axioms two_copy_fourier_duality
#print axioms close_pairs_le_rescaled_fourier_band

/-- In the original paper's coordinates: set c to −2π and the right-hand side
is precisely its Fourier integral (2.1). One constant works for every input. -/
theorem close_pairs_le_fourier_band :
    ∃ δ > (0:ℝ), ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] {c R : ℝ}, c ≠ 0 → 0 < R →
      R * (differenceLaw μ).real (Metric.ball 0 (δ/(|c| * R))) / 4 ≤
        ∫ z in Metric.ball (0:ℝ) R, ‖charFun μ (c*z)‖^2 := by
  obtain ⟨δ,hδ,h⟩ := close_pairs_le_rescaled_fourier_band
  refine ⟨δ,hδ,?_⟩
  intro μ _ c R hc hR
  let f (x : ℝ) := ‖charFun μ (c*x)‖^2
  have hscale : (∫ z in Icc (-1:ℝ) 1, f (z*R)) =
      R⁻¹ * ∫ z in Metric.ball (0:ℝ) R, f z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_right _ hR.ne', smul_eq_mul, neg_one_mul, one_mul,
      intervalIntegral.integral_of_le (neg_le_self hR.le), integral_Ioc_eq_integral_Ioo,
      Real.ball_eq_Ioo, zero_sub, zero_add]
  have hμ := h μ (c*R) (mul_ne_zero hc hR.ne')
  rw [abs_mul, abs_of_pos hR] at hμ
  have h' : (differenceLaw μ).real (Metric.ball 0 (δ/(|c| * R))) / 4 ≤
      R⁻¹ * ∫ z in Metric.ball (0:ℝ) R, f z := by
    rw [← hscale]
    simpa only [f, mul_assoc, mul_comm R] using hμ
  have hh := mul_le_mul_of_nonneg_left h' hR.le
  rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hh
  exact (by simpa only [mul_div_assoc] using hh)

#print axioms close_pairs_le_fourier_band

/-- Every exponent strictly below the paper's Fourier correlation dimension
gives a close-pair power bound at every sufficiently small positive scale. -/
theorem close_pair_growth_of_lt_correlationDimension (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) (hκ : s < lowerCorrelationDimension μ) :
    ∃ B > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r > 0, r ≤ r₀ →
      (differenceLaw μ).real (Metric.ball 0 r) ≤ B*r^s := by
  let c : ℝ := -(2*Real.pi)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  obtain ⟨t,hst,C,hC,T,hT,hF⟩ : ∃ t, s < t ∧ ∃ C > (0:ℝ), ∃ T > (0:ℝ), ∀ R ≥ T,
      (∫ x in Metric.ball (0:ℝ) R, ‖charFun μ (c*x)‖^2) ≤ C*R^(1-t) := by
    by_contra hn
    apply hκ.not_ge
    apply Real.sSup_le _ hs
    intro t ht
    exact le_of_not_gt fun hst => hn ⟨t,hst,ht.2.2⟩
  obtain ⟨δ,hδ,h⟩ := close_pairs_le_fourier_band
  let a := δ/|c|
  have ha : 0 < a := div_pos hδ (abs_pos.mpr hc)
  have hM : 0 < max 1 T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨4*C*(a⁻¹)^s, by positivity, a/(max 1 T), div_pos ha hM, ?_⟩
  intro r hr hsmall
  let R := a/r
  have hR : 0 < R := div_pos ha hr
  have hMR : max 1 T ≤ R := (le_div_iff₀ hr).2
    (by simpa only [mul_comm] using (le_div_iff₀ hM).mp hsmall)
  have hcut : δ/(|c| * R) = r := by
    dsimp [R,a]
    field_simp [hr.ne', hδ.ne', (abs_pos.mpr hc).ne']
  have hpair := (h μ hc hR).trans (hF R ((le_max_right _ _).trans hMR))
  have weaker : R^(1-t) ≤ R^(1-s) := Real.rpow_le_rpow_of_exponent_le
    ((le_max_left _ _).trans hMR) (by linarith)
  have hbound := hpair.trans (mul_le_mul_of_nonneg_left weaker hC.le)
  rw [hcut, sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one] at hbound
  have hmass : (differenceLaw μ).real (Metric.ball 0 r) ≤ 4*C*R^(-s) := by
    apply le_of_mul_le_mul_left (a := R) _ hR
    linarith only [hbound]
  have hpow : R^(-s) = (a⁻¹)^s*r^s := by
    rw [Real.rpow_neg_eq_inv_rpow]
    have he : R⁻¹ = a⁻¹*r := by dsimp [R]; rw [inv_div, div_eq_inv_mul]
    rw [he, Real.mul_rpow (inv_nonneg.mpr ha.le) hr.le]
  simpa only [hpow, mul_assoc] using hmass

#print axioms close_pair_growth_of_lt_correlationDimension


end BanajiYu
