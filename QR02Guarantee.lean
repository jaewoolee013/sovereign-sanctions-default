import QR02World
import QR01Guarantee
import QR02SwitchBase

/-! Adapted from QR01Robust, QR01Split and QR01Guarantee. The construction uses a strict
free default at zero and an attained repayment at a positive weight. No assumption
that an arbitrary optimal default survives priority is used. -/
open Set MeasureTheory
namespace QR01
namespace Game
variable {g : Game}
theorem reversal_priority (h : g.Regular) (hGc : Continuous g.G) (h0 : ¬ g.D.Best true (g.res g.x0)) {y1 : ℝ} (hy1 : g.Adm y1 true)
    (hlt : g.harm y1 true < g.harm g.x0 false) :
    ∃ s L, 0 ≤ s ∧ s < g.x0 ∧ 0 < L ∧ L < 1 ∧ ∀ (S : ℝ → ℝ) (θ : ℝ), 0 < θ → MonotoneOn S (Icc 0 g.x0) → ContinuousOn S (Icc 0 g.x0) →
      (∀ y ∈ Icc 0 s, S y = 0) → S g.x0 = θ → Changes (g.withSurplus S (θ * L)).OnlyT 1 false := by
  have hfree : g.AdmT g.x0 false := ⟨mem_x0 h,h0⟩
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = (g.harm g.x0 false - g.harm y1 true) / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; linarith
  have hx0 : 0 < g.x0 := by
    refine lt_of_le_of_ne h.x0_nonneg fun e => h0 ?_
    have : y1 = g.x0 := le_antisymm hy1.1.2 (by rw [← e]; exact hy1.1.1)
    rw [← this]; exact hy1.2
  -- near the free quantity there is no repayment, and default does more damage than `y1`
  have hcD : ContinuousOn (fun y => g.harm y false) (Icc 0 g.x0) := by
    unfold harm Debtor.war
    exact hGc.comp_continuousOn ((res_cont h).sub continuousOn_const)
  have ev1 : ∀ᶠ y in nhdsWithin g.x0 (Icc 0 g.x0), g.harm y1 true + δ < g.harm y false :=
    (hcD g.x0 (mem_x0 h)).eventually (lt_mem_nhds (by rw [hδe]; linarith))
  have ev2 : ∀ᶠ y in nhdsWithin g.x0 (Icc 0 g.x0), ¬ g.Adm y true := by
    have : {y | g.Adm y true}ᶜ ∈ nhds g.x0 := (repay_compact h).isClosed.isOpen_compl.mem_nhds fun hy => h0 hy.2
    exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds this) fun y hy => hy
  obtain ⟨s, hs0, hsx, hs⟩ : ∃ s, 0 ≤ s ∧ s < g.x0 ∧ ∀ y ∈ Icc s g.x0, g.harm y1 true + δ < g.harm y false ∧ ¬ g.Adm y true := by
    have ev := ev1.and ev2
    rw [Filter.eventually_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter] at ev
    obtain ⟨V, hV, hsub⟩ := ev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨max 0 (g.x0 - ε / 2), le_max_left _ _, max_lt hx0 (by linarith), fun y hy => hsub ⟨hball ?_, ?_⟩⟩
    · have := (le_max_right 0 (g.x0 - ε / 2)).trans hy.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2]
    · exact ⟨(le_max_left _ _).trans hy.1, hy.2⟩
  have hRs : ∀ y, g.Adm y true → y ≤ s := fun y hy => by
    by_contra hc'
    exact (hs y ⟨(not_le.1 hc').le, hy.1.2⟩).2 hy
  -- claims and weight
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = g.G (g.D.y0 - g.D.φ0) := ⟨_, rfl⟩
  have low : ∀ y, g.Adm y false → Gm ≤ g.harm y false := by
    intro y hy
    rw [hGm]
    refine h.G_mono ?_
    have := h.ρ_nonneg y hy.1
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false]; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = |g.harm y1 true - Gm| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact abs_nonneg _
  have hM1 : g.harm y1 true - Gm ≤ M := by rw [hM]; exact le_abs_self _
  obtain ⟨L, hL⟩ : ∃ L, L = (M + δ) / (M + 2 * δ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (M + δ) := ⟨_, rfl⟩
  have d1 : 0 < M + δ := by linarith
  have d2 : 0 < M + 2 * δ := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL1 : L < 1 := by rw [hL, div_lt_one d2]; linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have k1 : 1 - L < t * δ := by
    rw [hL, ht, show 1 - (M + δ) / (M + 2 * δ) = δ / (M + 2 * δ) by field_simp; ring, one_div_mul_eq_div]
    exact div_lt_div_of_pos_left hδ d1 (by linarith)
  have k2 : t * M < L := by
    rw [hL, ht, one_div_mul_eq_div, div_lt_div_iff₀ d1 d2]
    nlinarith
  refine ⟨s, L, hs0, hsx, hL0, hL1, fun S θ hθ hSm hSc hSs hSx => ?_⟩
  have hS1 : ∀ y ∈ Icc 0 g.x0, S y ≤ θ := fun y hy => by rw [← hSx]; exact hSm hy (mem_x0 h) hy.2
  have hS0 : ∀ y ∈ Icc 0 g.x0, 0 ≤ S y := fun y hy => by
    rw [← hSs 0 ⟨le_rfl, hs0⟩]; exact hSm ⟨le_rfl, h.x0_nonneg⟩ hy hy.1
  have hSR : ∀ y, g.Adm y true → S y = 0 := fun y hy => hSs y ⟨hy.1.1, hRs y hy⟩
  have pD : ∀ η y, (g.withSurplus S (θ * L)).pay η y false = S y + 0 - η * g.harm y false := fun η y => rfl
  have pR : ∀ η y, (g.withSurplus S (θ * L)).pay η y true = S y + θ * L - η * g.harm y true := fun η y => rfl
  refine ⟨fun i => if i = 0 then 0 else θ * t, fun i j hij hj => ?_, le_rfl, fun i hi => ?_⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa using mul_pos hθ ht0
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · -- weight zero
      have hθL : θ * L < θ := by nlinarith
      simp only [ite_true, Even.zero]
      constructor
      · refine ⟨g.x0, hfree, fun y r hy => ?_⟩
        cases r
        · rw [pD, pD, hSx]; linarith [hS1 y hy.1]
        · rw [pD, pR, hSx, hSR y (admR_eq.mp hy)]; linarith
      · rintro ⟨y, hy, hb⟩
        have := hb g.x0 false hfree
        rw [Bool.not_false, pD, pR, hSx, hSR y (admR_eq.mp hy)] at this
        linarith
    · -- weight `θ t`: repayment at `y1` is better than every default
      have e : (if Even 1 then false else !false) = true := by simp
      rw [e]
      simp only [one_ne_zero, ite_false]
      have hno : ¬ (g.withSurplus S (θ * L)).Out (θ * t) false := by
        rintro ⟨y, hy, hb⟩
        have hy' : g.Adm y false := hy
        have := hb y1 true hy1
        rw [pD, pR, hSR y1 hy1] at this
        have goal : S y + 0 - θ * t * g.harm y false < 0 + θ * L - θ * t * g.harm y1 true := by
          rcases le_total y s with hys | hys
          · rw [hSs y ⟨hy'.1.1, hys⟩]
            have a1 := mul_le_mul_of_nonneg_left (low y hy') ht0.le
            have a2 := mul_le_mul_of_nonneg_left hM1 ht0.le
            have : 0 < θ * (L - t * (g.harm y1 true - g.harm y false)) := mul_pos hθ (by linarith)
            linarith
          · have h1 := mul_lt_mul_of_pos_left (hs y ⟨hys, hy'.1.2⟩).1 ht0
            have h2 := hS1 y hy'.1
            have : 0 < θ * (L - 1 + t * (g.harm y false - g.harm y1 true)) := mul_pos hθ (by linarith)
            linarith
        exact absurd this (not_le.2 goal)
      have reg := sharp_regular h hSm (mul_pos hθ hL0)
      obtain ⟨x,hx⟩ := (exists_opt reg hSc hGc (mul_pos hθ ht0).le).resolve_right hno
      refine ⟨⟨x,optR_to_priority reg hx⟩, ?_⟩
      rintro ⟨y,hy⟩
      exact hno ⟨y,admT_adm reg hy.1,fun _ _ ha => (hx.2 _ _ ha).trans (hy.2 _ _ (optR_to_priority reg hx).1)⟩

lemma onlyPriority_congr {g g' : Game} (h0 : g'.x0 = g.x0) (hD : g'.D = g.D) (hG : g'.G = g.G) (hL : g'.L = g.L)
    (hρ : ∀ x ∈ Icc 0 g.x0, g'.ρ x = g.ρ x) (hS : ∀ x ∈ Icc 0 g.x0, g'.S x = g.S x) (η : ℝ) (r : Bool) :
    g'.OnlyT η r ↔ g.OnlyT η r := by
  have res : ∀ x ∈ Icc 0 g.x0, g'.res x = g.res x := fun x hx => by unfold Game.res; rw [hD, hρ x hx]
  have adm : ∀ x r, g'.AdmT x r ↔ g.AdmT x r := by
    intro x r
    unfold AdmT
    rw [h0]
    exact and_congr_right fun hx => by rw [hD, res x hx]
  have pay : ∀ x r, x ∈ Icc 0 g.x0 → g'.pay η x r = g.pay η x r := by
    intro x r hx
    unfold Game.pay claim harm
    rw [hS x hx, hL, hG, hD, res x hx]
  have out : ∀ r, g'.OutT η r ↔ g.OutT η r := by
    intro r
    constructor
    · rintro ⟨x, hx, hb⟩
      have hx' := (adm x r).1 hx
      refine ⟨x, hx', fun y s hy => ?_⟩
      rw [← pay y s hy.1, ← pay x r hx'.1]; exact hb y s ((adm y s).2 hy)
    · rintro ⟨x, hx, hb⟩
      refine ⟨x, (adm x r).2 hx, fun y s hy => ?_⟩
      have hy' := (adm y s).1 hy
      rw [pay y s hy'.1, pay x r hx.1]; exact hb y s hy'
  unfold OnlyT
  rw [out, out]

end Game
namespace World
variable {W W' : World} {pf xf zf zf' : ℝ}
theorem guaranteed_priority_iff (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.OnlyT 1 false) ↔
      ∀ y, (game W xf).Adm y true → W.D.war false (W.D.y0 + (pf * xf - W.C xf)) ≤ W.D.war true ((game W xf).res y) := by
  have reg := game_regular h
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  have eres : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  constructor
  · intro H y hy
    by_contra hc
    have hlt : (game W xf).harm y true < (game W xf).harm (game W xf).x0 false := hGs (by rw [eres]; exact not_le.1 hc)
    obtain ⟨s, L, hs0, hsx, hL0, hL1, hR⟩ := Game.reversal_priority reg hGc h0' hy hlt
    have hsx : s < xf := hsx
    -- the gain from the free quantity per unit share
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (∫ t in s..xf, W.price t) - pf * (xf - s) := ⟨_, rfl⟩
    have hxf := xf_mem h
    have ap : W.at_ s xf pf = xf := by
      have := at_price h hu (s := s) hxf
      rw [price_free h] at this; rw [this, max_eq_right hsx.le]
    have hθ0 : 0 < θ := by
      have := area h hu hs0 hsx h.free.price (y := s) ⟨le_rfl, hsx.le⟩ (by rw [ap]; exact hsx.ne)
      rw [ap, intervalIntegral.integral_same, sub_self, mul_zero, sub_zero, ← hθ] at this
      exact this
    obtain ⟨V, hV⟩ : ∃ V, V = W.D.κ + W.βh * W.D.B := ⟨_, rfl⟩
    rw [← hV] at hB
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) (V / θ) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (div_pos hB hθ0)
    have hε1 : ε ≤ 1 / 2 := by rw [hε]; exact min_le_left _ _
    have hε2 : ε * θ ≤ V := by
      have : ε ≤ V / θ := by rw [hε]; exact min_le_right _ _
      rwa [le_div_iff₀ hθ0] at this
    obtain ⟨a, ha⟩ : ∃ a, a = ε * θ * L / V := ⟨_, rfl⟩
    have hεθ : 0 < ε * θ := mul_pos hε0 hθ0
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have ha1 : a ≤ 1 := by rw [ha, div_le_one hB]; nlinarith
    have h' := divide_regular h hu hs0 hsx hε0 hε1 ha0
    have hd := divide_division h hu hs0 hsx hε0 ha1
    obtain ⟨c1, c2⟩ := divide_surplus h hu hs0 hsx hε0 hε1 ha0 ha1
    rw [← hθ] at c2
    have reg' := game_regular h'
    have hch := hR (game (W.divide s xf ε a) xf).S (ε * θ) hεθ reg'.S_mono (surplus_cont h') c1 c2
    refine H _ _ h' hd ((changesT_iff h' 1 false).2 ?_)
    refine (show ∀ {O O' : ℝ → Bool → Prop}, (∀ η r, O' η r ↔ O η r) → Changes O 1 false → Changes O' 1 false from
      fun {O O'} e ⟨η, k1, k2, k3⟩ => ⟨η, k1, k2, fun i hi => (e _ _).2 (k3 i hi)⟩) (fun η r => ?_) hch
    refine Game.onlyPriority_congr (g := (game W xf).withSurplus (game (W.divide s xf ε a) xf).S (ε * θ * L)) (g' := game (W.divide s xf ε a) xf) rfl rfl rfl ?_ (fun x hx => ?_) (fun x _ => rfl) η r
    · show a * (W.D.κ + W.βh * W.D.B) = ε * θ * L
      rw [← hV, ha]; field_simp
    · show (W.divide s xf ε a).price x * x - W.C x = W.price x * x - W.C x
      rw [price_eq h h' hd hx]
  · intro H W' zf' h' hd
    have reg' := game_regular h'
    have eb : ∀ x ∈ Icc 0 xf, ∀ r, (game W' xf).D.Best r ((game W' xf).res x) ↔ (game W xf).D.Best r ((game W xf).res x) := by
      intro x hx r
      show W'.D.Best r (W'.D.y0 + (W'.price x * x - W'.C x)) ↔ W.D.Best r (W.D.y0 + (W.price x * x - W.C x))
      rw [hd.debtor, hd.cost, price_eq h h' hd hx]
    have hn : ¬ (game W' xf).D.Best true ((game W' xf).res (game W' xf).x0) := fun a => h0' ((eb xf (xf_mem h) true).1 a)
    have hfree : (game W' xf).Adm (game W' xf).x0 false := by simpa using Game.adm_other reg' (r := true) (Game.mem_x0 reg') hn

    rw [changesT_iff h']
    rintro ⟨η,hη,hη0,he⟩
    have eo : (game W' xf).OnlyT (η 0) false := by simpa using he 0 (by decide)
    have er : (game W' xf).OnlyT (η 1) true := by simpa using he 1 (by decide)
    obtain ⟨y,hy⟩ := er.1
    have lt := Game.reversal_topT reg' hn hη0 (hη 0 1 (by decide) (by decide)) eo hy
    have hr := Game.admR_eq.mp hy.1
    have ge := H y ⟨hr.1, (eb y hr.1 true).1 hr.2⟩
    change W'.price y * y - W'.C y + (W'.D.φ0-W'.D.κ) < W'.price xf * xf-W'.C xf at lt
    rw [hd.debtor, hd.cost, price_eq h h' hd hr.1, price_free h'] at lt
    change W.D.y0 + (pf * xf - W.C xf) - W.D.φ0 ≤ W.D.y0 + (W.price y * y - W.C y) - W.D.κ at ge
    linarith

theorem guaranteed_priority_front (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) (hκ : W.D.φ0 < W.D.κ)
    (hfl : W.D.fl < W.D.war false (W.D.y0 + (pf * xf - W.C xf))) (he : ∃ y, (game W xf).Adm y true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.OnlyT 1 false) ↔
      W.D.Best false (W.D.y0 + (pf * xf - W.C xf) + (W.D.κ - W.D.φ0)) := by
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  have eres : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  have := Game.condition_front (game_regular h) hκ h0' (by rw [eres]; exact hfl) he
  rw [eres] at this
  exact (guaranteed_priority_iff h hu hGs hGc hB h0).trans this

/-- **Payment due below the date 0 cost of default.** Exactly if net oil revenue without sanctions is at most the cost difference `φ0 - κ`. -/
theorem guaranteed_priority_back (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) (hκ : W.D.κ < W.D.φ0) (he : ∃ y, (game W xf).Adm y true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.OnlyT 1 false) ↔ pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ := by
  have eρ : (game W xf).ρ (game W xf).x0 = pf * xf - W.C xf := by
    show W.price xf * xf - W.C xf = _
    rw [price_free h]
  have eres : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (game W xf).ρ (game W xf).x0 = _
    rw [eρ]
  have hρ0 : (game W xf).ρ 0 = 0 := by show W.price 0 * 0 - W.C 0 = 0; rw [h.cost_zero]; ring
  have := Game.condition_back (game_regular h) hρ0 hκ he
  rw [eres, eρ] at this
  exact (guaranteed_priority_iff h hu hGs hGc hB h0).trans this

end World
end QR01
