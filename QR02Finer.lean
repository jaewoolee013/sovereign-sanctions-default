import QR02Comprehensive

open QR01
namespace QR02.Oil
variable (w : Oil) (s : Shares) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)

/-- High and Low are weak counterfactual best responses even under priority. -/
theorem shares_finer (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L)
    (hk : D.κ < D.φ0) (hf : ¬ D.Best true (D.y0 + w.cash s w.xf)) (u : Bool) :
    let O := w.shareOnly s D G L u
    let H := D.Best false (D.y0 + w.cash s w.xf - (D.φ0-D.κ))
    let K := D.Best true (D.y0 + (D.φ0-D.κ))
    (H → ¬ Changes O 2 true) ∧ (K → ¬ Changes O 2 false) ∧
      (H → K → ¬ Changes O 1 true) := by
  have hr := w.shared_regular s D G L hd hg hl
  have e : D.y0 = (w.shared s D G L).res 0 := by
    change _ = D.y0 + w.cash s 0
    simp [cash,poly]
  dsimp only
  rw [share_only_eq]
  have ee : D.y0 + (D.φ0-D.κ) = (w.shared s D G L).res 0 + (D.φ0-D.κ) := congrArg (· + _) e
  rw [ee]
  rcases w.shared_cover s D G L with h|h
  · cases u
    · exact Game.finer hr h hk hf
    · exact Game.finerT hr h hk hf
  · cases u
    · exact (Game.rising hr h hk hf).2
    · exact (Game.risingT hr h hk hf).2

theorem full_finer (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L)
    (hk : D.κ < D.φ0) (hf : ¬ D.Best true (D.y0 + w.revenue w.xf)) (u : Bool) :
    let O := w.only D G L u
    let H := D.Best false (D.y0 + w.revenue w.xf - (D.φ0-D.κ))
    let K := D.Best true (D.y0 + (D.φ0-D.κ))
    (H → ¬ Changes O 2 true) ∧ (K → ¬ Changes O 2 false) ∧
      (H → K → ¬ Changes O 1 true) := by
  have b := w.shares_finer full D G L hd hg hl hk (by rwa [cash_full]) u
  rw [share_only_eq,shared_full,cash_full] at b
  cases u
  · rw [only_original]; exact b
  · rw [only_priority]; exact b

end QR02.Oil
