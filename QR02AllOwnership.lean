import QR02Partial

/-! Proportional, price-responsive trade under partial public ownership.
The certificate at the two explicit weights adapts QR02Proportional and
QR02Ownership to every share pair, including nonconcave revenues. -/
noncomputable section
open Set QR01
namespace QR02.Oil
variable (w : Oil) (s : Shares)

def retainedRatio (x : ℝ) := x / (w.k s + s.h*x)

lemma cash_zero : w.cash s 0 = 0 := by simp [cash,poly]

namespace SCut
variable {w s} {D : Debtor} {b : ℝ} (c : w.SCut s D b)
include c

lemma free_pos : 0 < w.cash s w.xf := lt_of_le_of_lt (w.cash_nonneg s c.hb) c.fiscal_lt

lemma k_pos : 0 < w.k s := by
  refine lt_of_le_of_ne (w.k_nonneg s) (fun he => ?_)
  obtain ⟨ht,hm⟩ := (w.k_zero_iff s).mp he.symm
  have hp := c.free_pos
  simp [cash,poly,Shares.h,he.symm,ht,hm] at hp

lemma denom_pos {x : ℝ} (hx : x ∈ Icc 0 w.xf) : 0 < w.k s + s.h*x := by
  rcases le_total 0 s.h with h|h
  · exact add_pos_of_pos_of_nonneg c.k_pos (mul_nonneg h hx.1)
  have hh : 0 < w.k s + s.h*w.xf := by
    apply pos_of_mul_pos_left _ w.xf_pos.le
    rw [show (w.k s + s.h*w.xf)*w.xf = w.cash s w.xf by unfold cash poly; ring]
    exact c.free_pos
  exact lt_of_lt_of_le hh (add_le_add le_rfl (mul_le_mul_of_nonpos_left hx.2 h))

lemma ratio_id {x : ℝ} (hx : x ∈ Icc 0 w.xf) : w.retainedRatio s x * w.cash s x = x^2 := by
  have h := c.denom_pos hx
  unfold retainedRatio cash poly
  rw [div_mul_eq_mul_div,div_eq_iff h.ne']; ring

lemma ratio_lt : w.retainedRatio s b < w.retainedRatio s w.xf := by
  unfold retainedRatio
  rw [div_lt_div_iff₀ (c.denom_pos c.hb) (c.denom_pos ⟨w.xf_pos.le,le_rfl⟩)]
  linarith [mul_pos (sub_pos.mpr c.below) c.k_pos]
end SCut

lemma cashPayR (D : Debtor) (M t x : ℝ) :
    (w.shared s D id (w.θ/2*M)).pay (w.θ/2*t) x true =
    w.θ/2 * (M - t*(D.y0-D.κ) + (x^2-t*w.cash s x)) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,shared,id_eq,
    surplus,ite_true]
  ring

lemma cashPayD (D : Debtor) (M t x : ℝ) :
    (w.shared s D id (w.θ/2*M)).pay (w.θ/2*t) x false =
    w.θ/2 * (t*(D.φ0-D.κ) - t*(D.y0-D.κ) + (x^2-t*w.cash s x)) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,shared,id_eq,
    surplus,Bool.false_eq_true,ite_false]
  ring

lemma cashPositive {D : Debtor} {L b η : ℝ} (c : w.SCut s D b) (hL : 0 ≤ L) (he : 0 ≤ η)
    (h : w.SDval s D L b η < (w.shared s D id L).pay η 0 true) :
    ∀ u, w.shareOnly s D id L u η true := by
  obtain ⟨h1,h2,h3,h4⟩ := c.formulas hL he
  have hlt : w.SDval s D L b η < w.SRval s D L b η :=
    lt_of_lt_of_le h (le_max_left _ _)
  have e : (w.shared s D id L).pay η w.xf false < w.SRval s D L b η :=
    lt_of_le_of_lt (le_max_right _ _) hlt
  intro u
  cases u
  · exact ⟨h1.mpr hlt.le,fun h' => not_le_of_gt hlt (h2.mp h')⟩
  · exact ⟨h3.mpr hlt.le,fun h' => not_le_of_gt e ((max_le_iff.mp (h4.mp h')).1)⟩

lemma cashNegative {D : Debtor} {L b η : ℝ} (c : w.SCut s D b) (hL : 0 ≤ L) (he : 0 ≤ η)
    (h : max (w.SRval s D L b η) ((w.shared s D id L).pay η b false) < (w.shared s D id L).pay η w.xf false) :
    ∀ u, w.shareOnly s D id L u η false := by
  obtain ⟨h1,h2,h3,h4⟩ := c.formulas hL he
  have hlt : w.SRval s D L b η < w.SDval s D L b η :=
    lt_of_lt_of_le (max_lt_iff.mp h).1 (le_max_right _ _)
  intro u
  cases u
  · exact ⟨h2.mpr hlt.le,fun h' => not_le_of_gt hlt (h1.mp h')⟩
  · exact ⟨h4.mpr h.le,fun h' => not_le_of_gt hlt (h3.mp h')⟩

namespace SCut
variable {w s} {D : Debtor} {b : ℝ} (c : w.SCut s D b)
include c

/-- Open interval of normalized claims supporting a common reversal at two
explicit weights, with no assumption on optimal-policy existence in between. -/
theorem normalized_reversal {M : ℝ}
    (low : w.retainedRatio s w.xf*(D.φ0-D.κ) < M)
    (high : M < w.retainedRatio s w.xf*(D.φ0-D.κ) +
      (w.retainedRatio s w.xf - w.retainedRatio s b)*(w.cash s w.xf-(D.φ0-D.κ))) :
    ∀ u, Changes (w.shareOnly s D id (w.θ/2*M) u) 1 false := by
  have ht := c.ratio_lt
  have ht0 : 0 ≤ w.retainedRatio s b := div_nonneg c.hb.1 (c.denom_pos c.hb).le
  have hu0 : 0 < w.retainedRatio s w.xf := ht0.trans_lt ht
  have hd := sub_pos.mpr c.cost
  have hk := half_pos w.hθ
  have hM : 0 < M := (mul_pos hu0 hd).trans low
  have hL := (mul_pos hk hM).le
  have f := c.ratio_id ⟨w.xf_pos.le,le_rfl⟩
  have a := c.ratio_id c.hb
  have l := mul_lt_mul_of_pos_right ht hd
  have m := mul_le_mul_of_nonneg_right ht.le (w.cash_nonneg s c.hb)
  have hh : 0 < w.cash s w.xf-(D.φ0-D.κ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) hn]
  have z := mul_pos (sub_pos.mpr ht) hh
  have first : ∀ u, w.shareOnly s D id (w.θ/2*M) u (w.θ/2*w.retainedRatio s b) false := by
    apply w.cashNegative s c hL (mul_nonneg hk.le ht0)
    unfold SRval
    simp only [max_lt_iff,w.cashPayR,w.cashPayD,w.cash_zero s]
    refine ⟨⟨mul_lt_mul_of_pos_left ?_ hk,mul_lt_mul_of_pos_left ?_ hk⟩,mul_lt_mul_of_pos_left ?_ hk⟩ <;>
      linarith
  have last : ∀ u, w.shareOnly s D id (w.θ/2*M) u (w.θ/2*w.retainedRatio s w.xf) true := by
    apply w.cashPositive s c hL (mul_pos hk hu0).le
    unfold SDval
    simp only [max_lt_iff,w.cashPayR,w.cashPayD,w.cash_zero s]
    refine ⟨mul_lt_mul_of_pos_left ?_ hk,mul_lt_mul_of_pos_left ?_ hk⟩ <;> linarith
  exact fun u => changes_one (r:=false) (mul_nonneg hk.le ht0) (mul_lt_mul_of_pos_left ht hk)
    (first u) (last u)
end SCut
end QR02.Oil

namespace QR02.Oil
variable {w : Oil} {s : Shares} {D : Debtor} {b : ℝ}

theorem SCut.scale (c : w.SCut s D b) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    (w.divide u hu).SCut s D b :=
  ⟨c.debtor,c.cost,c.free,c.hb,c.repay,c.default,c.last⟩

theorem SCut.small (c : w.SCut s D b) (h : w.cash s w.xf ≤ D.φ0-D.κ) {L : ℝ}
    (hL : 0 ≤ L) (u : Bool) : ¬ Changes (w.shareOnly s D id L u) 1 false := by
  have reg := w.shared_regular s D _ _ c.debtor monotone_id hL
  cases u
  · rw [share_only_eq,ite_eq_right (by decide)]
    refine (Game.changes_of_no_return fun _ _ ha hab oa ob =>
      Game.no_reversal reg (c.df L) (fun y hy => ?_) ha hab oa ob).1
    change D.y0+w.cash s w.xf-D.φ0 ≤ D.y0+w.cash s y-D.κ
    linarith [w.cash_nonneg s hy.1]
  · rw [share_only_eq,ite_eq_left rfl]
    exact (Game.priority_small reg c.free h).1

/-- A single choice of import share and debt share works for both rules.
The debt face value V can be arbitrarily small but must be positive. -/
theorem SCut.reversal (c : w.SCut s D b) (h : D.φ0-D.κ < w.cash s w.xf)
    {V : ℝ} (hv : 0 < V) :
    ∃ θ, ∃ ht : θ ∈ Ioo (0:ℝ) 1, ∃ α ∈ Ioo (0:ℝ) 1,
      ∀ u, Changes ((w.divide θ ht).shareOnly s D id (α*V) u) 1 false := by
  have ht := c.ratio_lt
  have hf : 0 < w.retainedRatio s w.xf := div_pos w.xf_pos (c.denom_pos ⟨w.xf_pos.le,le_rfl⟩)
  have hm := mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)
  obtain ⟨M,lo,hi⟩ := exists_between (lt_add_of_pos_right
    (w.retainedRatio s w.xf*(D.φ0-D.κ)) hm)
  have hM := (mul_pos hf (sub_pos.mpr c.cost)).trans lo
  let θ := min (1/2) (V/M)
  have ht' : θ ∈ Ioo (0:ℝ) 1 := ⟨lt_min (by norm_num) (div_pos hv hM),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hmv : θ*M ≤ V := (le_div_iff₀ hM).mp (min_le_right _ _)
  have hθ := ht'.1
  refine ⟨θ,ht',θ/2*M/V,⟨by positivity,(div_lt_one hv).mpr (by linarith)⟩,?_⟩
  rw [div_mul_cancel₀ _ hv.ne']
  exact (c.scale θ ht').normalized_reversal lo hi

/-- Proportional, price-responsive buyers only. V is κ + β_h B. -/
theorem shares_proportional_guarantee (hd : D.Regular) (hk : D.κ < D.φ0)
    (hf : ¬ D.Best true (D.y0 + w.cash s w.xf))
    (he : ∃ x ∈ Icc 0 w.xf, D.Best true (D.y0 + w.cash s x))
    {V : ℝ} (hv : 0 < V) (u : Bool) :
    (∀ θ, ∀ ht : θ ∈ Ioo (0:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1,
      ¬ Changes ((w.divide θ ht).shareOnly s D id (α*V) u) 1 false) ↔
      w.cash s w.xf ≤ D.φ0-D.κ := by
  obtain ⟨b,c⟩ := make_scut hd hk hf he
  constructor
  · intro no
    by_contra! h
    obtain ⟨θ,ht,α,ha,rev⟩ := c.reversal h hv
    exact no θ ht α ⟨ha.1.le,ha.2.le⟩ (rev u)
  · intro h θ ht α ha
    exact (c.scale θ ht).small h (mul_nonneg ha.1 hv.le) u
end QR02.Oil
