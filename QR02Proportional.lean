import QR02Formula
noncomputable section
open Set QR01

namespace QR02.Oil
variable (w : Oil)

/-- Keep total demand and costs fixed. Only the foreign purchasing shares change. -/
def divide (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : Oil :=
  {w with θ := u, hθ := hu.1, hθ1 := hu.2}

def ratio (x : ℝ) : ℝ := x / (w.A - w.d/2 - 11*x/8)

lemma denom_pos {x : ℝ} (hx : x ≤ w.xf) : 0 < w.A - w.d/2 - 11*x/8 := by
  unfold xf at hx
  linarith [w.hd,w.hA]

lemma ratio_id {x : ℝ} (hx : x ≤ w.xf) : w.ratio x * w.revenue x = x^2 := by
  have h := w.denom_pos hx
  unfold ratio revenue price cost
  rw [div_mul_eq_mul_div,div_eq_iff h.ne']; ring

lemma ratio_lt {x : ℝ} (hx : x < w.xf) : w.ratio x < w.ratio w.xf := by
  unfold ratio
  rw [div_lt_div_iff₀ (w.denom_pos hx.le) (w.denom_pos le_rfl)]
  linarith [mul_pos (sub_pos.mpr hx) (show 0 < w.A-w.d/2 by linarith [w.hA,w.hd])]

lemma payR (D : Debtor) (M t x : ℝ) :
    (w.game D id (w.θ/2*M)).pay (w.θ/2*t) x true =
    w.θ/2 * (M - t*(D.y0-D.κ) + (x^2-t*w.revenue x)) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,game,id_eq,
    surplus,ite_true]
  ring

lemma payD (D : Debtor) (M t x : ℝ) :
    (w.game D id (w.θ/2*M)).pay (w.θ/2*t) x false =
    w.θ/2 * (t*(D.φ0-D.κ) - t*(D.y0-D.κ) + (x^2-t*w.revenue x)) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,game,id_eq,
    surplus,Bool.false_eq_true,ite_false]
  ring

lemma positive_only {D : Debtor} {L b η : ℝ} (c : w.Cut D b) (hL : 0 ≤ L) (he : 0 ≤ η)
    (h : w.Dval D L b η < (w.game D id L).pay η 0 true) :
    ∀ u, w.only D id L u η true := by
  obtain ⟨h1,h2,h3,h4⟩ := c.formulas hL he
  have hlt : w.Dval D L b η < w.Rval D L b η :=
    lt_of_lt_of_le h (le_max_left _ _)
  have e : (w.game D id L).pay η w.xf false < w.Rval D L b η :=
    lt_of_le_of_lt (le_max_right _ _) hlt
  intro u
  cases u
  · exact ⟨h1.mpr hlt.le,fun h' => not_le_of_gt hlt (h2.mp h')⟩
  · exact ⟨h3.mpr hlt.le,fun h' => not_le_of_gt e ((max_le_iff.mp (h4.mp h')).1)⟩

lemma negative_only {D : Debtor} {L b η : ℝ} (c : w.Cut D b) (hL : 0 ≤ L) (he : 0 ≤ η)
    (h : max (w.Rval D L b η) ((w.game D id L).pay η b false) < (w.game D id L).pay η w.xf false) :
    ∀ u, w.only D id L u η false := by
  obtain ⟨h1,h2,h3,h4⟩ := c.formulas hL he
  have hlt : w.Rval D L b η < w.Dval D L b η :=
    lt_of_lt_of_le (max_lt_iff.mp h).1 (le_max_right _ _)
  intro u
  cases u
  · exact ⟨h2.mpr hlt.le,fun h' => not_le_of_gt hlt (h1.mp h')⟩
  · exact ⟨h4.mpr h.le,fun h' => not_le_of_gt hlt (h3.mp h')⟩

namespace Cut
variable {w} {D : Debtor} {b : ℝ} (c : w.Cut D b)
include c

/-- Open interval of normalized claims supporting a common reversal at two
explicit weights, with no assumption on optimal-policy existence in between. -/
theorem normalized_reversal {M : ℝ}
    (low : w.ratio w.xf*(D.φ0-D.κ) < M)
    (high : M < w.ratio w.xf*(D.φ0-D.κ) +
      (w.ratio w.xf - w.ratio b)*(w.revenue w.xf-(D.φ0-D.κ))) :
    ∀ u, Changes (w.only D id (w.θ/2*M) u) 1 false := by
  have ht := w.ratio_lt c.below
  have ht0 : 0 ≤ w.ratio b := div_nonneg c.hb.1 (w.denom_pos c.hb.2).le
  have hu0 : 0 < w.ratio w.xf := ht0.trans_lt ht
  have hd := sub_pos.mpr c.cost
  have hk := half_pos w.hθ
  have hM : 0 < M := (mul_pos hu0 hd).trans low
  have hL := (mul_pos hk hM).le
  have f := w.ratio_id le_rfl
  have a := w.ratio_id c.hb.2
  have l := mul_lt_mul_of_pos_right ht hd
  have m := mul_le_mul_of_nonneg_right ht.le (w.revenue_nonneg c.hb)
  have hh : 0 < w.revenue w.xf-(D.φ0-D.κ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) hn]
  have z := mul_pos (sub_pos.mpr ht) hh
  have first : ∀ u, w.only D id (w.θ/2*M) u (w.θ/2*w.ratio b) false := by
    apply w.negative_only c hL (mul_nonneg hk.le ht0)
    unfold Rval
    simp only [max_lt_iff,w.payR,w.payD,w.revenue_zero]
    refine ⟨⟨mul_lt_mul_of_pos_left ?_ hk,mul_lt_mul_of_pos_left ?_ hk⟩,mul_lt_mul_of_pos_left ?_ hk⟩ <;>
      linarith
  have last : ∀ u, w.only D id (w.θ/2*M) u (w.θ/2*w.ratio w.xf) true := by
    apply w.positive_only c hL (mul_pos hk hu0).le
    unfold Dval
    simp only [max_lt_iff,w.payR,w.payD,w.revenue_zero]
    refine ⟨mul_lt_mul_of_pos_left ?_ hk,mul_lt_mul_of_pos_left ?_ hk⟩ <;> linarith
  exact fun u => changes_one (r:=false) (mul_nonneg hk.le ht0) (mul_lt_mul_of_pos_left ht hk)
    (first u) (last u)
end Cut
end QR02.Oil
