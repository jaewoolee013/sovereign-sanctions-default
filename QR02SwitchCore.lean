import QR01Main

/-! A damage function with zero right slope at the first missing D point. -/
noncomputable section
namespace QR02.Switch

def bump (a x : ℝ) : ℝ := x + (max 0 (min 1 (a + 1 - x))) ^ 2 / 2

theorem bump_continuous (a : ℝ) : Continuous (bump a) := by
  unfold bump
  fun_prop

theorem bump_ge (a x : ℝ) : x ≤ bump a x :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))

theorem bump_hi {a x : ℝ} (h : a + 1 ≤ x) : bump a x = x := by
  unfold bump
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]
  ring

theorem bump_mid {a x : ℝ} (h : a ≤ x) (h' : x ≤ a + 1) :
    bump a x = a + 1/2 + (x-a)^2/2 := by
  unfold bump
  rw [min_eq_right (by linarith : a + 1 - x ≤ 1), max_eq_right (sub_nonneg.mpr h')]
  ring

theorem bump_strictMono (a : ℝ) : StrictMono (bump a) := by
  intro x y hxy
  let c (t : ℝ) := max 0 (min 1 (a + 1 - t))
  have hx : c x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hy : c y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hx' : 0 ≤ c x := le_max_left _ _
  have hy' : 0 ≤ c y := le_max_left _ _
  have hc : c x - c y ≤ y - x := by
    unfold c
    simp only [min_def, max_def]
    split_ifs <;> linarith
  change x + (c x)^2 / 2 < y + (c y)^2 / 2
  rcases le_or_gt (c x) (c y) with h | h
  · nlinarith only [hxy, hx', h]
  · nlinarith only [hc, mul_pos (sub_pos.mpr h) (show 0 < 2 - c x - c y by linarith)]

/-- At the virtual threshold, the second-order damage loss never offsets
    a sufficiently small first-order improvement in surplus. -/
theorem bump_improve {η : ℝ} (hη : 0 ≤ η) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/6 ∧ η * (bump 28 (28+6*s-s^2) - bump 28 28) < s := by
  let s := 1 / (36*(η+1))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/6 := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he : s * (36 * (η + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨s, hs, hs', ?_⟩
  have hd : 0 ≤ 6*s-s^2 := by nlinarith
  have hd' : 6*s-s^2 ≤ 6*s := by nlinarith
  rw [bump_mid (by linarith : (28:ℝ) ≤ 28+6*s-s^2) (by linarith), bump_mid le_rfl (by norm_num)]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) hη
  nlinarith only [hm, hs, sq_pos_of_pos hs, congrArg (fun t : ℝ => t*s) he]

end QR02.Switch
