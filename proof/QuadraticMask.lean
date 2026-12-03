import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Real Finset
noncomputable section
namespace CantorTransfers.Quadratic

def mask (x : ℝ) : ℝ := (1 + 2 * cos (4 * π * x)) / 3
def hull (x : ℝ) : Prop := |x| ≤ 1/7
def child (d : ℤ) (x : ℝ) : ℝ := (d + x) / 8

theorem child_hull {x : ℝ} (hx : hull x) {d : ℤ} (hd : |d| ≤ 1) : hull (child d x) := by
  have hd' : |(d:ℝ)| ≤ 1 := by exact_mod_cast hd
  unfold hull at *
  unfold child
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  linarith [abs_add_le (d:ℝ) x]

private theorem cos_lower {x a : ℝ} (h : |x| ≤ a) (ha : a ≤ π) : cos a ≤ cos x := by
  simpa only [Real.cos_abs] using
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) ha h

theorem mask_nonneg {x : ℝ} (hx : hull x) : 0 ≤ mask x := by
  have h : |4*π*x| ≤ 2*π/3 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*π)]
    unfold hull at hx
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le,Real.pi_pos]
  have ht := cos_lower h (by linarith [Real.pi_pos])
  have he : cos (2*π/3) = -(1/2:ℝ) := by
    rw [show 2*π/3 = π-π/3 by ring, Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_pi_div_three]
    ring
  rw [he] at ht
  unfold mask
  linarith

theorem phase_positive {x z : ℝ} (hx : hull x) (hz : hull z) :
    1/2 ≤ cos (2*π*(z+x^2)) := by
  have hsum : |z+x^2| ≤ 1/6 := by
    have hx' := (abs_le.mp hx)
    have hz' := (abs_le.mp hz)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x,mul_nonneg (by linarith [hx'.1] : 0 ≤ x+1/7)
        (by linarith [hx'.2] : 0 ≤ 1/7-x)]
  have hh : |2*π*(z+x^2)| ≤ π/3 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [mul_le_mul_of_nonneg_left hsum Real.pi_pos.le]
  simpa only [Real.cos_pi_div_three] using cos_lower hh (by linarith [Real.pi_pos])

theorem next_mask (z : ℝ) :
    (mask (child (-1) z) + mask (child 0 z) + mask (child 1 z))/3 =
      1/3 + 2/9*cos (π*z/2) := by
  unfold child mask
  push_cast
  rw [show 4*π*((-1+z)/8) = π*z/2 - π/2 by ring,
      show 4*π*((0+z)/8) = π*z/2 by ring,
      show 4*π*((1+z)/8) = π*z/2 + π/2 by ring,
      Real.cos_sub_pi_div_two,Real.cos_add_pi_div_two]
  ring

theorem next_mask_lower {z : ℝ} (hz : hull z) :
    4/9 ≤ (mask (child (-1) z) + mask (child 0 z) + mask (child 1 z))/3 := by
  rw [next_mask]
  have hh : |π*z/2| ≤ π/3 := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold hull at hz
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le,Real.pi_pos]
  have ht := cos_lower hh (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at ht
  linarith

def maskedStep (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (mask (child (-1) z) * g (child (-1) z) + mask (child 0 z) * g (child 0 z) +
    mask (child 1 z) * g (child 1 z))/3

def maskedWords : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => maskedStep (maskedWords n)

theorem masked_words_lower (n : ℕ) {z : ℝ} (hz : hull z) :
    (4/9:ℝ)^n ≤ maskedWords n z := by
  induction n generalizing z with
  | zero => simp [maskedWords]
  | succ n ih =>
    have h (d : ℤ) (hd : |d|≤1) := mul_le_mul_of_nonneg_left (ih (child_hull hz hd))
      (mask_nonneg (child_hull hz hd))
    have hneg := h (-1) (by decide)
    have hzero := h 0 (by decide)
    have hone := h 1 (by decide)
    have hm := mul_le_mul_of_nonneg_right (next_mask_lower hz)
      (by positivity : 0 ≤ (4/9:ℝ)^n)
    rw [pow_succ]
    change _ ≤ maskedStep (maskedWords n) z
    unfold maskedStep
    linarith

#print axioms next_mask
#print axioms phase_positive
#print axioms masked_words_lower
end CantorTransfers.Quadratic
