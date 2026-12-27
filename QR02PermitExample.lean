import QR02Rule
import QR02OilPriority

/-! Licence retention matters when import and debt holdings cannot be adjusted. -/
noncomputable section
open Set QR01
namespace QR02.Oil.Ex.Licence

def reduced : Shares := ⟨1,19/180,by norm_num,by norm_num⟩

lemma cut_at {s : Shares} {x : ℝ} (hs : s.τ = 1)
    (hm : StrictMonoOn (w.cash s) (Icc 0 w.xf))
    (hx : x ∈ Icc 0 w.xf) (hv : w.cash s x = 27) : w.SCut s l.debtor x := by
  have hf : w.cash s w.xf = 43 := by
    rw [free_income,hs,xf_eq]
    norm_num [w]
  have hb : ∀ y ∈ Icc (0:ℝ) w.xf, l.debtor.Best true
      (l.debtor.y0 + w.cash s y) ↔ w.cash s y ≤ 27 := by
    intro y hy
    rw [Lin.best_iff ok (w.cash_nonneg s hy)]
    norm_num [l]
    constructor <;> intro <;> linarith
  refine ⟨Lin.debtor_regular ok,sooner id,?_,hx,(hb x hx).mpr hv.le,?_,?_⟩
  · rw [hb w.xf ⟨w.xf_pos.le,le_rfl⟩,hf]
    norm_num
  · rw [Lin.best_iff ok (w.cash_nonneg s hx),hv]
    norm_num [l]
  · intro y hy hr
    exact (hm.le_iff_le hy hx).mp (((hb y hy).mp hr).trans hv.ge)

lemma full_cut : w.SCut full l.debtor 2 := by
  apply cut_at rfl
  · rw [cash_full]
    exact revenue_mono
  · rw [xf_eq]; norm_num
  · rw [cash_full,revenue_eq]; norm_num

lemma reduced_cut : w.SCut reduced l.debtor (5/2) := by
  apply cut_at rfl
  · rw [cash_strict_iff,xf_eq]
    norm_num [w,k,Shares.h,reduced]
  · rw [xf_eq]; norm_num
  · norm_num [w,cash,k,Shares.h,reduced,poly]

lemma high : full_cut.lines.U - 13/4 = 29/108 ∧ full_cut.lines.Q full_cut.lines.z = 25/16 ∧
    full_cut.lines.J = 43 ∧ full_cut.lines.δ = 30 := by
  norm_num [Lines.U,Lines.Q,SCut.lines,retainedRatio,w,xf,k,full,Shares.h,cash,poly,
    l,Lin.debtor,surplus,max_def]

lemma low : reduced_cut.lines.U - 13/4 = -1/432 ∧ reduced_cut.lines.J = 43 := by
  norm_num [Lines.U,Lines.Q,SCut.lines,retainedRatio,w,xf,k,reduced,Shares.h,cash,poly,
    l,Lin.debtor,surplus,max_def]

theorem changes_with_retention (T : Bool) :
    Changes (w.shareOnly full l.debtor id (13/4) T) 1 false ∧
    ¬ Changes (w.shareOnly reduced l.debtor id (13/4) T) 1 false := by
  rw [full_cut.fixed_reversal_iff (by norm_num) T,
      reduced_cut.fixed_reversal_iff (by norm_num) T]
  obtain ⟨hu,hq,hj,hd⟩ := high
  refine ⟨⟨by linarith,by linarith,Or.inr (Or.inl (by linarith))⟩,fun h => ?_⟩
  linarith [h.2.1,low.1]

/-- Same production, demand, ownership of production, debt schedule and claims.
Only the fraction of licence revenue accruing to the treasury is changed. -/
theorem fixed_counterexample :
    l.debtor.Regular ∧ w.θ = 1/2 ∧ l.α = 13/64 ∧
    full.τ = reduced.τ ∧ full.μ = 1 ∧ reduced.μ = 19/180 ∧
    w.cash full w.xf = 43 ∧ w.cash reduced w.xf = 43 ∧
    ∀ T, let L := l.α*(l.debtor.κ+1/2*l.debtor.B)
         Changes (w.shareOnly full l.debtor id L T) 1 false ∧
         ¬ Changes (w.shareOnly reduced l.debtor id L T) 1 false := by
  refine ⟨Lin.debtor_regular ok,rfl,rfl,rfl,rfl,rfl,high.2.2.1,low.2,?_⟩
  rw [claim]
  exact changes_with_retention

end QR02.Oil.Ex.Licence
