import QR02OilAccounts
import QR02Spec

noncomputable section
open Set QR01
namespace QR02.Oil

variable (w : Oil)

def game (D : Debtor) (G : ℝ → ℝ) (L : ℝ) : Game :=
  ⟨w.xf, w.revenue, w.surplus, D, G, L⟩

theorem revenue_zero : w.revenue 0 = 0 := by simp [revenue, cost]
theorem revenue_nonneg {x : ℝ} (hx : x ∈ Icc 0 w.xf) : 0 ≤ w.revenue x := by
  rcases hx.1.eq_or_lt with h|h
  · rw [←h,w.revenue_zero]
  · exact (w.revenue_positive h hx.2).le

theorem revenue_cont : Continuous w.revenue := by
  unfold revenue price cost
  fun_prop

theorem surplus_cont : Continuous w.surplus := by
  unfold surplus
  fun_prop

theorem surplus_strictMono : StrictMonoOn w.surplus (Icc 0 w.xf) :=
  fun _ hx _ _ h => w.surplus_strict hx.1 h

theorem game_regular {D : Debtor} {G : ℝ → ℝ} {L : ℝ}
    (hD : D.Regular) (hG : Monotone G) (hL : 0 ≤ L) : (w.game D G L).Regular :=
  ⟨hD, w.xf_pos.le, w.revenue_cont.continuousOn, fun _ => w.revenue_nonneg,
    w.surplus_strictMono.monotoneOn, hG, hL⟩

theorem game_shape (D : Debtor) (G : ℝ → ℝ) (L : ℝ) : (w.game D G L).Shape := by
  constructor
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    change a*w.revenue x + b*w.revenue y ≤ w.revenue (a*x+b*y)
    apply sub_nonneg.mp
    have h : w.revenue (a*x+b*y) - (a*w.revenue x + b*w.revenue y) =
        a*b*(x-y)^2*11/8 := by
      rw [show b = 1-a by linarith]
      unfold revenue price cost
      ring
    rw [h]
    positivity
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    change w.surplus (a*x+b*y) ≤ a*w.surplus x + b*w.surplus y
    apply sub_nonneg.mp
    have h : a*w.surplus x + b*w.surplus y - w.surplus (a*x+b*y) =
        a*b*(x-y)^2*w.θ/2 := by
      rw [show b = 1-a by linarith]
      unfold surplus
      ring
    rw [h]
    have ht := w.hθ
    positivity

end QR02.Oil
