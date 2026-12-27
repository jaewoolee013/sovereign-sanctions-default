import QR01World

/-!
# Q-R01, where the war utility and the damage come from

At date 0 the debtor splits the resources `w` that are left between consumption and war spending `s`, with period
utility `-1/c - k²/s`. Any order of the two choices gives the same result, since the split depends on `w` only.
War spending is a constant share of `w`, the value is `-(1+k)²/w`, and damage proportional to war spending
is linear in `w`. This is the form used in the examples.
-/

open Set

namespace QR01

/-- The best split between consumption `w - s` and war spending `s`. -/
theorem war_split {k w s : ℝ} (hk : 0 < k) (hs : s ∈ Ioo 0 w) :
    -(w - s)⁻¹ - k ^ 2 * s⁻¹ ≤ (1 + k) ^ 2 * -w⁻¹ ∧
    (-(w - s)⁻¹ - k ^ 2 * s⁻¹ = (1 + k) ^ 2 * -w⁻¹ ↔ s = k / (1 + k) * w) := by
  obtain ⟨h0, h1⟩ := hs
  have hw : 0 < w := h0.trans h1
  have hc : 0 < w - s := sub_pos.2 h1
  have key : (1 + k) ^ 2 * -w⁻¹ - (-(w - s)⁻¹ - k ^ 2 * s⁻¹) = ((1 + k) * s - k * w) ^ 2 / (w * (w - s) * s) := by
    field_simp; ring
  have hp : 0 < w * (w - s) * s := by positivity
  constructor
  · have : 0 ≤ ((1 + k) * s - k * w) ^ 2 / (w * (w - s) * s) := by positivity
    linarith
  · have hk1 : 1 + k ≠ 0 := by linarith
    constructor
    · intro e
      rw [e, sub_self, eq_comm, div_eq_zero_iff] at key
      rcases key with e | e
      · have := pow_eq_zero_iff (two_ne_zero) |>.1 e
        field_simp; linarith
      · exact absurd e hp.ne'
    · intro e
      have : (1 + k) * s - k * w = 0 := by rw [e]; field_simp; ring
      rw [this] at key
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at key
      linarith

/-- The best split is available. -/
lemma war_share {k w : ℝ} (hk : 0 < k) (hw : 0 < w) : k / (1 + k) * w ∈ Ioo 0 w := by
  have : k / (1 + k) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact ⟨by positivity, by nlinarith⟩

end QR01
