import QR01Falling

/-!
# Q-R01, large weights and weight zero when default costs more now and the debtor defaults without sanctions

For large weights the outcome is the one that can leave the smaller war budget. Repayment can leave `y0 - κ` (embargo). Default leaves less exactly if the debtor
would default with oil revenue `φ0 - κ`.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- If one play with outcome `r` does less damage, by a margin, than every play with the other outcome, then `r` is the only outcome for all large weights. -/
lemma late_of_gap (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) {r : Bool} {z δ : ℝ} (hz : g.Adm z r) (hδ : 0 < δ)
    (hgap : ∀ x, g.Adm x (!r) → g.harm z r + δ ≤ g.harm x (!r)) : ∃ b, 0 ≤ b ∧ ∀ η, b < η → g.Only η r := by
  have m0 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  have hs := h.S_mono m0 (mem_x0 h) h.x0_nonneg
  have hL := h.L_nonneg
  refine ⟨(g.S g.x0 - g.S 0 + g.L) / δ, div_nonneg (by linarith) hδ.le, fun η hη => ?_⟩
  have hη0 : 0 ≤ η := (div_nonneg (by linarith) hδ.le).trans hη.le
  rw [div_lt_iff₀ hδ] at hη
  have no : ¬ g.Out η (!r) := by
    rintro ⟨x, hx, hb⟩
    have k := hb _ _ hz
    have c1 := h.S_mono m0 hz.1 hz.1.1
    have c2 := h.S_mono hx.1 (mem_x0 h) hx.1.2
    have c3 := mul_le_mul_of_nonneg_left (hgap x hx) hη0
    have c4 : g.claim (!r) - g.claim r ≤ g.L := by
      unfold claim
      cases r
      · simp
      · simp; linarith
    unfold pay at k
    linarith
  refine ⟨?_, no⟩
  have ex := exists_opt h hS hG hη0
  cases r
  · exact ex.resolve_left no
  · exact ex.resolve_right no

/-- **Large weights.** Default costs more now and the debtor defaults without sanctions. If it would strictly prefer repayment with revenue `φ0 - κ`, repayment is the only
outcome for all large weights. If it would strictly prefer default, default is. -/
theorem late_weights (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) (hGs : StrictMono g.G) (hκ : g.D.κ < g.D.φ0)
    (hρ0 : g.ρ 0 = 0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    (¬ g.D.Best false (g.D.y0 + (g.D.φ0 - g.D.κ)) → ∃ b, 0 ≤ b ∧ ∀ η, b < η → g.Only η true) ∧
      (¬ g.D.Best true (g.D.y0 + (g.D.φ0 - g.D.κ)) → ∃ b, 0 ≤ b ∧ ∀ η, b < η → g.Only η false) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have m0 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  have hx0 : g.Adm g.x0 false := by simpa using adm_other h (r := true) (mem_x0 h) h0
  have r0 : g.res 0 = g.D.y0 := by unfold res; rw [hρ0]; ring
  constructor
  · intro hL
    have a0 : g.Adm 0 true := by
      refine (adm_nonempty h 0 m0).resolve_right fun hD => hL (Debtor.best_up h.debtor hr hD.2 ?_)
      rw [r0]; linarith
    obtain ⟨m, hm, hmin⟩ := (adm_compact h hr).exists_isMinOn ⟨_, hx0⟩ (f := g.ρ) (h.ρ_cont.mono fun x hx => hx.1)
    have hm : g.Adm m false := hm
    have hgt : g.D.φ0 - g.D.κ < g.ρ m := by
      by_contra hc
      exact hL (Debtor.best_up h.debtor hr hm.2 (by unfold res; linarith [not_lt.1 hc]))
    refine late_of_gap h hS hG a0 (δ := g.harm m false - g.harm 0 true) (sub_pos.2 ?_) fun x hx => ?_
    · unfold harm; exact hGs (by rw [hDf, hDt, hρ0]; linarith)
    · have : g.ρ m ≤ g.ρ x := hmin (show x ∈ {x | g.Adm x false} from by simpa using hx)
      have : g.harm m false ≤ g.harm x false := h.G_mono (by rw [hDf, hDf]; linarith)
      simp only [Bool.not_true]; linarith
  · intro hL
    -- a default that leaves less than any repayment
    obtain ⟨z, hz, hlt⟩ : ∃ z, g.Adm z false ∧ g.ρ z < g.D.φ0 - g.D.κ := by
      by_cases hne : ∃ x, g.Adm x true
      · obtain ⟨u, hu, hmax⟩ := (repay_compact h).exists_isMaxOn hne (f := g.ρ) (h.ρ_cont.mono fun x hx => hx.1)
        have hu : g.Adm u true := hu
        have h1 : g.ρ u < g.D.φ0 - g.D.κ := by
          by_contra hc
          refine hL (best_down h hκ hu.2 (by unfold res; linarith [not_lt.1 hc]) ?_)
          have := h.debtor.floor
          unfold Debtor.Feasible Debtor.war Debtor.now
          simp only [Bool.false_eq_true, ite_false]; linarith
        rcases lt_or_ge (g.ρ g.x0) (g.D.φ0 - g.D.κ) with c | c
        · exact ⟨_, hx0, c⟩
        · obtain ⟨z, hz, ez⟩ := exists_quantity h hu.1 (m := g.D.y0 + (g.ρ u + (g.D.φ0 - g.D.κ)) / 2) (by
            unfold res; rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
          have ez' : g.ρ z = (g.ρ u + (g.D.φ0 - g.D.κ)) / 2 := by unfold res at ez; linarith
          have iz : z ∈ Icc 0 g.x0 := ⟨hu.1.1.trans hz.1, hz.2⟩
          refine ⟨z, (adm_nonempty h z iz).resolve_left fun hR => ?_, by rw [ez']; linarith⟩
          have : g.ρ z ≤ g.ρ u := hmax hR
          rw [ez'] at this; linarith
      · refine ⟨0, (adm_nonempty h 0 m0).resolve_left fun hR => hne ⟨_, hR⟩, by rw [hρ0]; linarith⟩
    refine late_of_gap h hS hG hz (δ := g.G (g.D.y0 - g.D.κ) - g.harm z false) (sub_pos.2 ?_) fun x hx => ?_
    · unfold harm; exact hGs (by rw [hDf]; linarith)
    · have : g.G (g.D.y0 - g.D.κ) ≤ g.harm x true := h.G_mono (by rw [hDt]; linarith [h.ρ_nonneg x hx.1])
      simp only [Bool.not_false]; linarith

/-- **Weight zero.** Default is the only outcome exactly if every repayment that a limit can induce brings less oil surplus and debt service than free trade. -/
theorem zero_weight (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    g.Only 0 false ↔ ∀ x, g.Adm x true → g.S x + g.L < g.S g.x0 := by
  have hx0 : g.Adm g.x0 false := by simpa using adm_other h (r := true) (mem_x0 h) h0
  constructor
  · intro ho x hx
    obtain ⟨y, hy⟩ := ho.1
    have k := strictly_better ho hy (y := x) (by simpa using hx)
    have := h.S_mono hy.1.1 (mem_x0 h) hy.1.1.2
    unfold pay claim at k
    simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, zero_mul] at k
    linarith
  · intro H
    have no : ¬ g.Out 0 true := by
      rintro ⟨x, hx, hb⟩
      have k := hb _ _ hx0
      unfold pay claim at k
      simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul] at k
      linarith [H x hx]
    exact ⟨(exists_opt h hS hG le_rfl).resolve_left no, by simpa using no⟩

end Game

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- `late_weights` and `zero_weight` for the market model. -/
theorem ends_of_the_scale (h : W.Regular pf xf zf) (hs : W.Strict) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true) :
    (¬ W.D.Best false (W.D.y0 + (W.D.φ0 - W.D.κ)) → ∃ b, 0 ≤ b ∧ ∀ η, b < η → W.Only η true) ∧
      (¬ W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ)) → ∃ b, 0 ≤ b ∧ ∀ η, b < η → W.Only η false) ∧
      (W.Only 0 false ↔ ∀ x, (game W xf).Adm x true → (game W xf).S x + W.claims < W.B zf - pf * zf) := by
  have reg := game_regular h
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  have hρ0 : (game W xf).ρ 0 = 0 := by show W.price 0 * 0 - W.C 0 = 0; rw [h.cost_zero]; ring
  simp only [only_iff h]
  obtain ⟨a, b⟩ := Game.late_weights reg (surplus_cont h) hs.G_cont hs.G_strict hκ hρ0 h0'
  refine ⟨a, b, ?_⟩
  have e : (game W xf).S (game W xf).x0 = W.B zf - pf * zf := by
    have hx := xf_mem h
    have hb := (price_spec h hx).2.1
    rw [price_free h] at hb
    show W.B (W.bought xf) - W.price xf * W.bought xf = _
    rw [price_free h, h.free_unique _ hb]
  rw [← e]
  exact Game.zero_weight reg (surplus_cont h) hs.G_cont h0'

end World

end QR01
