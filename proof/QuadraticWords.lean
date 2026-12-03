import QuadraticMask

open Real Function
noncomputable section
namespace CantorTransfers.Quadratic

def step (h : ℝ → ℝ) (z : ℝ) := (h (child (-1) z) + h (child 0 z) + h (child 1 z))/3
def words (n : ℕ) (h : ℝ → ℝ) : ℝ → ℝ := step^[n] h
def wave (x : ℝ) := cos (2*π*x)
def masks : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => mask z * masks n (8*z)

theorem words_next (n : ℕ) (h : ℝ → ℝ) : words (n+1) h = step (words n h) :=
  Function.iterate_succ_apply' step n h

theorem wave_int (x : ℝ) (k : ℤ) : wave (x+k) = wave x := by
  unfold wave
  rw [show 2*π*(x+(k:ℝ)) = 2*π*x + (k:ℝ)*(2*π) by ring,cos_add_int_mul_two_pi]

theorem mask_int (x : ℝ) (k : ℤ) : mask (x+k) = mask x := by
  unfold mask
  rw [show 4*π*(x+(k:ℝ)) = 4*π*x+((2*k:ℤ):ℝ)*(2*π) by push_cast; ring,
      cos_add_int_mul_two_pi]

theorem masks_int (n : ℕ) (x : ℝ) (k : ℤ) : masks n (x+k) = masks n x := by
  induction n generalizing x k with
  | zero => rfl
  | succ n ih =>
    simp only [masks,mask_int]
    rw [show 8*(x+(k:ℝ))=8*x+((8*k:ℤ):ℝ) by push_cast; ring,ih]

theorem wave_digit (t v : ℝ) :
    (wave (t-2*v) + wave t + wave (t+2*v))/3 = wave t * mask v := by
  unfold wave mask
  rw [show 2*π*(t-2*v)=2*π*t-4*π*v by ring,
      show 2*π*(t+2*v)=2*π*t+4*π*v by ring,cos_sub,cos_add]
  ring

def phaseFunction (n : ℕ) (a c : ℤ) (x : ℝ) :=
  wave ((a:ℝ)*((8:ℝ)^n*x) + (c:ℝ)*((8:ℝ)^n*x)^2)

private lemma phase_next (n : ℕ) (a c : ℤ) :
    phaseFunction (n+1) a c = phaseFunction n (8*a) (64*c) := by
  funext x
  unfold phaseFunction
  congr 1
  push_cast
  rw [pow_succ]
  ring

private lemma digit_phase (z : ℝ) (a c d : ℤ) :
    wave (((8*a:ℤ):ℝ)*child d z+((64*c:ℤ):ℝ)*(child d z)^2) =
      wave ((a:ℝ)*z+(c:ℝ)*z^2+2*(c:ℝ)*z*(d:ℝ)) := by
  unfold child
  convert wave_int ((a:ℝ)*z+(c:ℝ)*z^2+2*(c:ℝ)*z*(d:ℝ)) (a*d+c*d^2) using 2
  push_cast
  ring

private lemma digit_masks (n : ℕ) (z : ℝ) (c d : ℤ) :
    masks n (((64*c:ℤ):ℝ)*child d z)=masks n (8*((c:ℝ)*z)) := by
  unfold child
  rw [show ((64*c:ℤ):ℝ)*(((d:ℝ)+z)/8) = 8*((c:ℝ)*z)+((8*c*d:ℤ):ℝ) by push_cast; ring]
  exact masks_int _ _ _

theorem physical_prefix (n : ℕ) (a c : ℤ) (z : ℝ) :
    words n (phaseFunction n a c) z = wave ((a:ℝ)*z+(c:ℝ)*z^2)*masks n ((c:ℝ)*z) := by
  induction n generalizing a c z with
  | zero => simp [words,phaseFunction,masks]
  | succ n ih =>
    rw [words_next,phase_next]
    simp only [step,ih,digit_phase,digit_masks,masks]
    push_cast
    have h := wave_digit ((a:ℝ)*z+(c:ℝ)*z^2) ((c:ℝ)*z)
    convert congrArg (fun b : ℝ => b * masks n (8*((c:ℝ)*z))) h using 1 <;>
      ring_nf

theorem legal_congr (n : ℕ) (h g : ℝ → ℝ) (z : ℝ)
    (eqn : ∀ x : ℝ, (∃ v : ℤ, 8^n*x=z+v) → h x=g x) : words n h z=words n g z := by
  induction n generalizing z with
  | zero => exact eqn z ⟨0,by simp⟩
  | succ n ih =>
    have sub (d : ℤ) : words n h (child d z)=words n g (child d z) := by
      apply ih
      rintro x ⟨v,hv⟩
      apply eqn
      refine ⟨d+8*v,?_⟩
      rw [pow_succ,show (8:ℝ)^n*8*x=8*(8^n*x) by ring,hv]
      unfold child
      push_cast
      ring
    simp only [words_next,step,sub]

private theorem masks_last (n : ℕ) (x : ℝ) : masks (n+1) x = masks n x*mask (8^n*x) := by
  induction n generalizing x with
  | zero => simp [masks]
  | succ n ih =>
    change mask x * masks (n+1) (8*x) = (mask x * masks n (8*x))*mask (8^(n+1)*x)
    rw [ih,pow_succ,show (8:ℝ)^n*(8*x)=8^n*8*x by ring,mul_assoc]
    ring

private theorem words_scale (n : ℕ) (a : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    words n (fun x => a*h x) z = a*words n h z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [words_next,step,ih]; ring

theorem weighted_words (n : ℕ) (h : ℝ → ℝ) (z : ℝ) :
    words n (fun x => masks n x*h x) z = (maskedStep^[n] h) z := by
  induction n generalizing z with
  | zero => simp [masks,words]
  | succ n ih =>
    have hx (w : ℝ) : words n (fun x => masks (n+1) x*h x) w =
        mask w * (maskedStep^[n] h) w := by
      rw [← ih,← words_scale]
      apply legal_congr
      rintro x ⟨v,hv⟩
      rw [masks_last,hv,mask_int]
      ring
    rw [words_next,Function.iterate_succ_apply']
    simp only [step,maskedStep,hx]

theorem weighted_lower (n : ℕ) (h : ℝ → ℝ) (hh : ∀ x, hull x → 1/2 ≤ h x)
    (z : ℝ) (hz : hull z) : 1/2 * (4/9:ℝ)^n ≤ (maskedStep^[n] h) z := by
  induction n generalizing z with
  | zero => simpa using hh z hz
  | succ n ih =>
    have h0 (d : ℤ) (hd : |d|≤1) := mul_le_mul_of_nonneg_left (ih _ (child_hull hz hd))
      (mask_nonneg (child_hull hz hd))
    have hm := mul_le_mul_of_nonneg_right (next_mask_lower hz)
      (by positivity : 0 ≤ 1/2*(4/9:ℝ)^n)
    rw [pow_succ,Function.iterate_succ_apply']
    change _ ≤ (mask (child (-1) z)*((maskedStep^[n] h) (child (-1) z)) +
      mask (child 0 z)*((maskedStep^[n] h) (child 0 z)) +
      mask (child 1 z)*((maskedStep^[n] h) (child 1 z)))/3
    linarith [h0 (-1) (by decide),h0 0 (by decide),h0 1 (by decide)]

/-- Exactly 2n actual independent signed digit choices, uniformly in the subsequent tail. -/
theorem physical_quadratic_words (n : ℕ) (z : ℝ) (hz : hull z) :
    1/2*(4/9:ℝ)^n ≤ words (n+n) (fun x => wave (64^n*(x+x^2))) z := by
  have hphase : (fun x : ℝ => wave (64^n*(x+x^2))) = phaseFunction n ((8:ℤ)^n) 1 := by
    funext x
    unfold phaseFunction
    congr 1
    push_cast
    rw [show (64:ℝ)^n = ((8:ℝ)^n)^2 by
      rw [show (64:ℝ)=8^2 by norm_num,← pow_mul, Nat.mul_comm, pow_mul]]
    ring
  rw [hphase,show words (n+n) (phaseFunction n ((8:ℤ)^n) 1) =
      words n (words n (phaseFunction n ((8:ℤ)^n) 1)) by
        unfold words; rw [Function.iterate_add_apply]]
  have he : words n (phaseFunction n ((8:ℤ)^n) 1) =
      fun x : ℝ => wave (8^n*x+x^2)*masks n x := by
    funext x
    simpa using physical_prefix n ((8:ℤ)^n) 1 x
  rw [he]
  calc
    _ ≤ (maskedStep^[n] (fun x => wave (z+x^2))) z :=
      weighted_lower _ _ (fun x hx => phase_positive hx hz) _ hz
    _ = words n (fun x => masks n x*wave (z+x^2)) z := (weighted_words _ _ _).symm
    _ = _ := by
      apply legal_congr
      rintro x ⟨v,hv⟩
      rw [hv,show z+(v:ℝ)+x^2=z+x^2+v by ring,wave_int,mul_comm]

#print axioms physical_prefix
#print axioms physical_quadratic_words
end CantorTransfers.Quadratic
