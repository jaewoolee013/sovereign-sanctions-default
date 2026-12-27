import QR01Natural

/-!
# Q-R01, the mirror case: the surplus gained per unit of the exporter's revenue falls

With concave total demand each further unit of revenue brings more oil surplus and the longest pattern is
repayment, default, repayment, default. Here the opposite curvature is treated, as with sufficiently convex demand: each further unit of net revenue brings less oil
surplus. The longest pattern is then default, repayment, default, repayment. So more than three changes need a market in which the surplus per unit of revenue
moves up and down.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- Net revenue rises with the quantity, and the average surplus per unit of additional revenue falls. -/
structure Falling (g : Game) : Prop where
  ρ_mono : StrictMonoOn g.ρ (Icc 0 g.x0)
  slope : ∀ a ∈ Icc 0 g.x0, ∀ b ∈ Icc 0 g.x0, ∀ c ∈ Icc 0 g.x0, ∀ d ∈ Icc 0 g.x0, a < b → c < d → a ≤ c → b ≤ d →
    (g.S d - g.S c) * (g.ρ b - g.ρ a) ≤ (g.S b - g.S a) * (g.ρ d - g.ρ c)

/-- Default at a lower and repayment at a higher weight, both unique: impossible if each decision can be induced with the war budget of the other. -/
lemma no_swap (h : g.Regular) (hf : g.Falling) (hκ : g.D.κ < g.D.φ0) {a b x y : ℝ} (hab : a < b) (oa : g.Only a false) (ob : g.Only b true)
    (hy : g.Opt a y false) (hx : g.Opt b x true) (hA : g.D.Best false (g.res x + (g.D.φ0 - g.D.κ))) (hB : g.D.Best true (g.res y - (g.D.φ0 - g.D.κ))) :
    False := by
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  -- default leaves strictly more for the war
  have hw : g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
    by_contra hc
    refine absurd (harm_strict hab oa hy (by simpa using hx)) (not_lt.2 ?_)
    simp only [Bool.not_false]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  have hxy : x < y := (hf.ρ_mono.lt_iff_lt hx.1.1 hy.1.1).1 (by linarith)
  have hc : ContinuousOn g.ρ (Icc x y) := h.ρ_cont.mono (Icc_subset_Icc hx.1.1.1 hy.1.1.2)
  obtain ⟨y', hy', ey⟩ : ∃ y' ∈ Icc x y, g.ρ y' = g.ρ x + (g.D.φ0 - g.D.κ) := intermediate_value_Icc hxy.le hc ⟨by linarith, hw.le⟩
  obtain ⟨x', hx', ex⟩ : ∃ x' ∈ Icc x y, g.ρ x' = g.ρ y - (g.D.φ0 - g.D.κ) := intermediate_value_Icc hxy.le hc ⟨by linarith, by linarith⟩
  have iY : y' ∈ Icc 0 g.x0 := ⟨hx.1.1.1.trans hy'.1, hy'.2.trans hy.1.1.2⟩
  have iX : x' ∈ Icc 0 g.x0 := ⟨hx.1.1.1.trans hx'.1, hx'.2.trans hy.1.1.2⟩
  have aY : g.Adm y' false := ⟨iY, by have : g.res y' = g.res x + (g.D.φ0 - g.D.κ) := by unfold res; rw [ey]; ring
                                      rw [this]; exact hA⟩
  have aX : g.Adm x' true := ⟨iX, by have : g.res x' = g.res y - (g.D.φ0 - g.D.κ) := by unfold res; rw [ex]; ring
                                     rw [this]; exact hB⟩
  have k1 := strictly_better oa hy (y := x') (by simpa using aX)
  have k2 := strictly_better ob hx (y := y') (by simpa using aY)
  have e1 : g.harm x' true = g.harm y false := by unfold harm; rw [hDf, hDt, ex]; congr 1; ring
  have e2 : g.harm y' false = g.harm x true := by unfold harm; rw [hDf, hDt, ey]; congr 1; ring
  simp only [Bool.not_true, Bool.not_false] at k1 k2
  unfold pay at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  have k : g.S x' - g.S x < g.S y - g.S y' := by linarith
  have q1 : x < x' := (hf.ρ_mono.lt_iff_lt hx.1.1 iX).1 (by linarith)
  have q2 : y' < y := (hf.ρ_mono.lt_iff_lt iY hy.1.1).1 (by linarith)
  have q := hf.slope x hx.1.1 x' iX y' iY y hy.1.1 q1 q2 hy'.1 hx'.2
  rw [ex, ey] at q
  have hδ : 0 < g.ρ y - (g.D.φ0 - g.D.κ) - g.ρ x := by linarith
  rw [show g.ρ y - (g.ρ x + (g.D.φ0 - g.D.κ)) = g.ρ y - (g.D.φ0 - g.D.κ) - g.ρ x by ring] at q
  linarith [le_of_mul_le_mul_right q hδ]

/-- With `φ0 - κ` more revenue than at a quantity that leads to repayment the debtor defaults, if a later unique default needs less war budget. -/
lemma room_above (h : g.Regular) (hκ : g.D.κ < g.D.φ0) {b c x z : ℝ} (hbc : b < c) (ob : g.Only b true) (hx : g.Opt b x true) (hz : g.Opt c z false) :
    g.D.Best false (g.res x + (g.D.φ0 - g.D.κ)) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  refine Debtor.best_up h.debtor hr hz.1.2 ?_
  by_contra hc
  refine absurd (harm_strict hbc ob hx (by simpa using hz)) (not_lt.2 ?_)
  simp only [Bool.not_true]
  unfold harm
  refine h.G_mono ?_
  have := not_le.1 hc
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true] at this ⊢
  linarith

/-- A debtor that repays also repays with less revenue, when repayment costs less now. -/
lemma best_down (h : g.Regular) (hκ : g.D.κ < g.D.φ0) {m m' : ℝ} (hb : g.D.Best true m') (hm : m ≤ m') (hf : g.D.Feasible false m) : g.D.Best true m := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  rcases hm.eq_or_lt with e | e
  · rw [e]; exact hb
  · refine (Debtor.best_or _ (Or.inr hf)).resolve_right fun hD => ?_
    exact (Debtor.best_strict h.debtor hr hD e).2 (by simpa using hb)

/-- With `φ0 - κ` less revenue than at a quantity that leads to default the debtor repays, if an earlier unique repayment had the larger war budget. -/
lemma room_below (h : g.Regular) (hκ : g.D.κ < g.D.φ0) {a b w x y : ℝ} (hab : a < b)
    (oa : g.Only a true) (hw : g.Opt a w true) (hy : g.Opt b y false) (hx : x ∈ Icc 0 g.x0) (hle : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ y) :
    g.D.Best true (g.res y - (g.D.φ0 - g.D.κ)) := by
  refine best_down h hκ hw.1.2 ?_ ?_
  · by_contra hc
    refine absurd (harm_strict hab oa hw (by simpa using hy)) (not_lt.2 ?_)
    simp only [Bool.not_true]
    unfold harm
    refine h.G_mono ?_
    have := not_le.1 hc
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true] at this ⊢
    linarith
  · have h1 := feasible_default h hx
    unfold Debtor.Feasible Debtor.war res at h1 ⊢
    linarith

/-- The war budget falls when default is followed by repayment. -/
lemma budget_falls (h : g.Regular) {a b x y : ℝ} (hab : a < b) (oa : g.Only a false) (hy : g.Opt a y false) (hx : g.Opt b x true) :
    g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
  by_contra hc
  refine absurd (harm_strict hab oa hy (by simpa using hx)) (not_lt.2 ?_)
  simp only [Bool.not_false]
  unfold harm
  refine h.G_mono ?_
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
  linarith [not_lt.1 hc]

/-- **The mirror classification.** Repayment, default, repayment, default is impossible. (1) If the debtor would repay with `φ0 - κ` less revenue than without
sanctions, default, repayment, default is impossible. (2) If it would default with revenue `φ0 - κ` above that of an embargo, repayment, default,
repayment is impossible. (3) If both hold, a change from default to repayment is impossible. -/
theorem falling (h : g.Regular) (hf : g.Falling) (hκ : g.D.κ < g.D.φ0) :
    ¬ Changes g.Only 3 true ∧
      (g.D.Best true (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 false) ∧
      (g.D.Best false (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 true) ∧
      (g.D.Best true (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.D.Best false (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 1 false) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have h00 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  have low : ∀ x ∈ Icc 0 g.x0, g.ρ 0 ≤ g.ρ x := fun x hx => hf.ρ_mono.monotoneOn h00 hx hx.1
  have top : ∀ x ∈ Icc 0 g.x0, g.ρ x ≤ g.ρ g.x0 := fun x hx => hf.ρ_mono.monotoneOn hx (mem_x0 h) hx.2
  -- the premises of `no_swap` from the two properties of the debtor
  have fromLow : ∀ {x}, g.D.Best false (g.res 0 + (g.D.φ0 - g.D.κ)) → x ∈ Icc 0 g.x0 → g.D.Best false (g.res x + (g.D.φ0 - g.D.κ)) := by
    intro x hL hx
    exact Debtor.best_up h.debtor hr hL (by unfold res; linarith [low x hx])
  have fromHigh : ∀ {x y}, g.D.Best true (g.res g.x0 - (g.D.φ0 - g.D.κ)) → x ∈ Icc 0 g.x0 → y ∈ Icc 0 g.x0 → g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ y →
      g.D.Best true (g.res y - (g.D.φ0 - g.D.κ)) := by
    intro x y hH hx hy hle
    refine best_down h hκ hH (by unfold res; linarith [top y hy]) ?_
    have h1 := feasible_default h hx
    unfold Debtor.Feasible Debtor.war res at h1 ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨η, hm, -, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    have o3 := ho 3 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1 o3
    simp only [Bool.not_true] at o1 o3
    have l01 := hm 0 1 (by omega) (by omega)
    have l12 := hm 1 2 (by omega) (by omega)
    have l23 := hm 2 3 (by omega) (by omega)
    obtain ⟨w, hw⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    obtain ⟨x, hx⟩ := o2.1
    obtain ⟨z, hz⟩ := o3.1
    exact no_swap h hf hκ l12 o1 o2 hy hx (room_above h hκ l23 o2 hx hz) (room_below h hκ l01 o0 hw hy hx.1.1 (budget_falls h l12 o1 hy hx).le)
  · rintro hH ⟨η, hm, -, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    have l01 := hm 0 1 (by omega) (by omega)
    have l12 := hm 1 2 (by omega) (by omega)
    obtain ⟨y, hy⟩ := o0.1
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨z, hz⟩ := o2.1
    exact no_swap h hf hκ l01 o0 o1 hy hx (room_above h hκ l12 o1 hx hz) (fromHigh hH hx.1.1 hy.1.1 (budget_falls h l01 o0 hy hx).le)
  · rintro hL ⟨η, hm, -, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    have l01 := hm 0 1 (by omega) (by omega)
    have l12 := hm 1 2 (by omega) (by omega)
    obtain ⟨w, hw⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    obtain ⟨x, hx⟩ := o2.1
    exact no_swap h hf hκ l12 o1 o2 hy hx (fromLow hL hx.1.1) (room_below h hκ l01 o0 hw hy hx.1.1 (budget_falls h l12 o1 hy hx).le)
  · rintro hH hL ⟨η, hm, -, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    have l01 := hm 0 1 (by omega) (by omega)
    obtain ⟨y, hy⟩ := o0.1
    obtain ⟨x, hx⟩ := o1.1
    exact no_swap h hf hκ l01 o0 o1 hy hx (fromLow hL hx.1.1) (fromHigh hH hx.1.1 hy.1.1 (budget_falls h l01 o0 hy hx).le)

end Game

end QR01
