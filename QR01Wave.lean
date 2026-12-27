import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Q-R01, a revenue curve with a small ripple

`s` is the distance of the oil price from the choke price. Net revenue is `s²/4` plus the ripple
`s⁴ cos (2π/s) / 300`, which changes sign infinitely often near the choke price.
-/

open Set Real

namespace QR01

noncomputable def ripple (s : ℝ) : ℝ := s ^ 4 / 300 * cos (2 * π / s)

noncomputable def wave (s : ℝ) : ℝ := s ^ 2 / 4 + ripple s

lemma ripple_zero : ripple 0 = 0 := by simp [ripple]

lemma wave_zero : wave 0 = 0 := by simp [wave, ripple]

lemma wave_one : wave 1 = 19 / 75 := by
  unfold wave ripple
  rw [div_one, cos_two_pi]; norm_num

lemma abs_ripple (s : ℝ) : |ripple s| ≤ s ^ 4 / 300 := by
  unfold ripple
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s ^ 4 / 300)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

/-- At the point `2 / k` the ripple is positive for even `k` and negative for odd `k`. -/
lemma ripple_at {k : ℕ} (hk : 0 < k) : ripple (2 / k) = (2 / (k : ℝ)) ^ 4 / 300 * (-1) ^ k := by
  have h : (k : ℝ) ≠ 0 := by positivity
  unfold ripple
  have : 2 * π / (2 / (k : ℝ)) = (k : ℝ) * π := by field_simp
  rw [this, cos_nat_mul_pi]

/-- For even `k` the ripple is too small to bring the curve below the parabola's tangent at `2 / k`. -/
lemma ripple_even {k : ℕ} (hk : 0 < k) (he : Even k) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < (s - 2 / k) ^ 2 / 4 + ripple s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / (k : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  rw [← ha]
  rcases h0.eq_or_lt with rfl | hs
  · rw [ripple_zero]; nlinarith [mul_pos ha0 ha0]
  by_cases hc : 0 ≤ cos (2 * π / s)
  · by_cases e : s = a
    · rw [e, sub_self, ha, ripple_at hk, he.neg_one_pow]; positivity
    · have : 0 < (s - a) ^ 2 := by have := sub_ne_zero.2 e; positivity
      have : 0 ≤ ripple s := by unfold ripple; positivity
      linarith
  · -- the phase is at least half a period away
    have hph : 1 / 2 ≤ |2 / s - k| := by
      by_contra hcon
      rw [not_le, abs_lt] at hcon
      apply hc
      have e : 2 * π / s = (2 / s - k) * π + k * π := by field_simp; ring
      obtain ⟨j, hj⟩ := he
      have e2 : (2 / s - k) * π + (k : ℝ) * π = (2 / s - k) * π + (j : ℕ) * (2 * π) := by
        rw [hj]; push_cast; ring
      rw [e, e2, cos_add_nat_mul_two_pi]
      exact (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hcon.1], by nlinarith [pi_pos, hcon.2]⟩).le
    have hka : (k : ℝ) = 2 / a := by rw [ha]; field_simp
    have hd : s * a / 4 ≤ |s - a| := by
      have : 2 / s - (k : ℝ) = 2 * (a - s) / (s * a) := by rw [hka]; field_simp
      rw [this, abs_div, abs_of_pos (mul_pos hs ha0), abs_mul, abs_two, le_div_iff₀ (mul_pos hs ha0),
        abs_sub_comm] at hph
      linarith
    have hq : s ^ 2 / 8 ≤ |s - a| := by
      rcases le_total (s / 2) a with h | h
      · nlinarith
      · rw [abs_of_nonneg (by linarith)]; nlinarith
    have hsq : (s ^ 2 / 8) ^ 2 ≤ (s - a) ^ 2 := by
      rw [← sq_abs (s - a)]; exact pow_le_pow_left₀ (by positivity) hq 2
    have hr := (abs_le.1 (abs_ripple s)).1
    have : 0 < s ^ 4 := by positivity
    nlinarith

lemma hasDerivAt_wave {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt wave (s / 2 + (4 * s ^ 3 / 300 * cos (2 * π / s) + s ^ 4 / 300 * (sin (2 * π / s) * (2 * π / s ^ 2)))) s := by
  unfold wave ripple
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (s / 2) s := by
    have := (hasDerivAt_pow 2 s).div_const 4
    convert this using 1
    push_cast; ring
  have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / 300) (4 * s ^ 3 / 300) s := by
    have := (hasDerivAt_pow 4 s).div_const 300
    convert this using 1
  have h3 : HasDerivAt (fun s : ℝ => 2 * π / s) (-(2 * π) / s ^ 2) s := by
    have := (hasDerivAt_inv hs).const_mul (2 * π)
    convert this using 1
    · funext y; exact div_eq_mul_inv _ _
    · rw [neg_div, mul_neg, div_eq_mul_inv]
  have h4 := h3.cos
  convert h1.add (h2.mul h4) using 1
  ring

lemma wave_continuous : Continuous wave := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    have hr : ContinuousAt ripple 0 := by
      unfold ContinuousAt
      rw [ripple_zero]
      refine squeeze_zero_norm (fun s => (norm_eq_abs _).trans_le (abs_ripple s)) ?_
      have : Filter.Tendsto (fun s : ℝ => s ^ 4 / 300) (nhds 0) (nhds ((0:ℝ) ^ 4 / 300)) :=
        (Continuous.div_const (continuous_pow 4) 300).tendsto 0
      rw [zero_pow (by norm_num), zero_div] at this
      exact this
    exact ((continuous_pow 2).div_const 4).continuousAt.add hr
  · exact (hasDerivAt_wave hs).continuousAt

lemma wave_strictMono : StrictMonoOn wave (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) wave_continuous.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨h0, h1⟩ := hs
  rw [(hasDerivAt_wave h0.ne').deriv]
  have e : s ^ 4 / 300 * (sin (2 * π / s) * (2 * π / s ^ 2)) = s ^ 2 * (2 * π) / 300 * sin (2 * π / s) := by
    field_simp
  rw [e]
  have c := neg_one_le_cos (2 * π / s)
  have d := neg_one_le_sin (2 * π / s)
  have hp := pi_le_four
  have hp0 := pi_pos
  have s2 : s ^ 2 ≤ s := by nlinarith
  have s3 : s ^ 3 ≤ s := by nlinarith [mul_pos h0 h0]
  have a1 : -(4 * s ^ 3 / 300) ≤ 4 * s ^ 3 / 300 * cos (2 * π / s) := by nlinarith [pow_pos h0 3]
  have a2 : -(s ^ 2 * (2 * π) / 300) ≤ s ^ 2 * (2 * π) / 300 * sin (2 * π / s) := by
    nlinarith [mul_pos (pow_pos h0 2) hp0]
  have a3 : s ^ 2 * (2 * π) ≤ s * 8 := by nlinarith [pow_pos h0 2]
  linarith

end QR01
