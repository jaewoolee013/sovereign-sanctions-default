import QR02Proportional
noncomputable section
open Set QR01
namespace QR02.Oil
variable {w : Oil} {D : Debtor} {b : ℝ}

theorem Cut.scale (c : w.Cut D b) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    (w.divide u hu).Cut D b :=
  ⟨c.debtor,c.cost,c.free,c.hb,c.repay,c.default,c.last⟩

theorem Cut.small (c : w.Cut D b) (h : w.revenue w.xf ≤ D.φ0-D.κ) {L : ℝ}
    (hL : 0 ≤ L) (u : Bool) : ¬ Changes (w.only D id L u) 1 false := by
  have reg := w.game_regular c.debtor monotone_id hL
  cases u
  · rw [only_original]
    refine (Game.changes_of_no_return fun _ _ ha hab oa ob =>
      Game.no_reversal reg (c.df L) (fun y hy => ?_) ha hab oa ob).1
    change D.y0+w.revenue w.xf-D.φ0 ≤ D.y0+w.revenue y-D.κ
    linarith [w.revenue_nonneg hy.1]
  · rw [only_priority]
    exact (Game.priority_small reg c.free h).1

/-- A single choice of import share and debt share works for both rules.
The debt face value V can be arbitrarily small but must be positive. -/
theorem Cut.reversal (c : w.Cut D b) (h : D.φ0-D.κ < w.revenue w.xf)
    {V : ℝ} (hv : 0 < V) :
    ∃ θ, ∃ ht : θ ∈ Ioo (0:ℝ) 1, ∃ α ∈ Ioo (0:ℝ) 1,
      ∀ u, Changes ((w.divide θ ht).only D id (α*V) u) 1 false := by
  have ht := w.ratio_lt c.below
  have hf : 0 < w.ratio w.xf := div_pos w.xf_pos (w.denom_pos le_rfl)
  have hm := mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)
  obtain ⟨M,lo,hi⟩ := exists_between (lt_add_of_pos_right
    (w.ratio w.xf*(D.φ0-D.κ)) hm)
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
theorem proportional_guarantee (hd : D.Regular) (hk : D.κ < D.φ0)
    (hf : ¬ D.Best true (D.y0 + w.revenue w.xf))
    (he : ∃ x ∈ Icc 0 w.xf, D.Best true (D.y0 + w.revenue x))
    {V : ℝ} (hv : 0 < V) (u : Bool) :
    (∀ θ, ∀ ht : θ ∈ Ioo (0:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1,
      ¬ Changes ((w.divide θ ht).only D id (α*V) u) 1 false) ↔
      w.revenue w.xf ≤ D.φ0-D.κ := by
  obtain ⟨b,c⟩ := make_cut hd hk hf he
  constructor
  · intro no
    by_contra! h
    obtain ⟨θ,ht,α,ha,rev⟩ := c.reversal h hv
    exact no θ ht α ⟨ha.1.le,ha.2.le⟩ (rev u)
  · intro h θ ht α ha
    exact (c.scale θ ht).small h (mul_nonneg ha.1 hv.le) u
end QR02.Oil
