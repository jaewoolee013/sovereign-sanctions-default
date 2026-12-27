import QR02SwitchFree
import QR02ExistEdge
import QR01Flat
/-!
# Q-R02: sharp directional upper bounds

Adapted from Q-R01 Four, Rising and Falling. Counterfactual defaults
are admitted only when repayment is ruled out. The mirror refinement
at an exact low tie uses weak dominance of virtual D instead, via
continuity on that branch. All global counts allow discontinuous G.
-/
open Set
namespace QR01
namespace Game
variable {g : Game}

lemma strictD_of_higher (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    {x y : ℝ} (hy : y ∈ Icc 0 g.x0) (hx : g.AdmT x false)
    (hlt : g.ρ x < g.ρ y) : g.AdmT y false := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  exact admD_eq.mpr ⟨hy,(Debtor.best_strict h.debtor hr (admT_adm h hx).2
    (show g.res x < g.res y by unfold res; linarith)).2⟩

/-- Repayment at a lower and default at a higher weight, both unique: impossible if default can leave as much for the war as repayment does and repayment as
little as default does. -/
lemma no_onsetT (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) {a b x y z : ℝ}
    (hab : a < b) (oa : g.OnlyT a true) (ob : g.OnlyT b false) (hx : g.OptT a x true) (hy : g.OptT b y false)
    (top : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ g.x0) (hz : g.Adm z true) (bot : g.ρ z + (g.D.φ0 - g.D.κ) ≤ g.ρ y) : False := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  obtain ⟨_, down⟩ := sets_are_intervals h hs hr h0
  have hx0 := mem_x0 h
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  -- repayment leaves strictly more for the war
  have hw : g.ρ y < g.ρ x + (g.D.φ0 - g.D.κ) := by
    by_contra hc
    refine absurd (harm_strictT hab oa hx (by simpa using hy)) (not_lt.2 ?_)
    simp only [Bool.not_true]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  -- a default with the war budget of the repayment, and a repayment with the war budget of the default
  obtain ⟨y', hy', ey⟩ : ∃ y' ∈ Icc y g.x0, g.ρ y' = g.ρ x + (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hy.1.1.2 (h.ρ_cont.mono (Icc_subset_Icc_left hy.1.1.1)) ⟨hw.le, top⟩
  have hzx : z < x := by
    by_contra hc
    have := hs.ρ_conc.min_le_of_mem_Icc hx.1.1 hx0 ⟨not_lt.1 hc, hz.1.2⟩
    rcases min_choice (g.ρ x) (g.ρ g.x0) with e | e <;> rw [e] at this <;> linarith
  obtain ⟨x', hx', ex⟩ : ∃ x' ∈ Icc z x, g.ρ x' = g.ρ y - (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hzx.le (h.ρ_cont.mono (Icc_subset_Icc hz.1.1 hx.1.1.2)) ⟨by linarith, by linarith⟩
  have aY : g.AdmT y' false := strictD_of_higher h hκ ⟨hy.1.1.1.trans hy'.1,hy'.2⟩ hy.1 (by linarith)
  have aX : g.Adm x' true := by simpa using down x' x (by simpa using admT_adm h hx.1) (hz.1.1.trans hx'.1) hx'.2
  have hyy : y < y' := lt_of_le_of_ne hy'.1 fun e => by rw [← e] at ey; linarith
  have hxx : x' < x := lt_of_le_of_ne hx'.2 fun e => by rw [e] at ex; linarith
  -- repayment happens at smaller quantities than default
  have hxy : x ≤ y := by
    by_contra hc
    have hlt := not_le.1 hc
    have e1 : g.ρ x ≤ g.ρ y := by
      by_contra hn
      exact (Debtor.best_strict h.debtor hr (admT_adm h hy.1).2 (show g.res y < g.res x by unfold res; linarith [not_le.1 hn])).2 (by simpa using (admT_adm h hx.1).2)
    have hxl : x < g.x0 := lt_of_le_of_ne hx.1.1.2 fun e => by rw [e] at top; linarith
    have := hs.ρ_conc.slope_anti_adjacent hy.1.1 hx0 hlt hxl
    have c1 : (g.ρ x - g.ρ y) / (x - y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have c2 : 0 < (g.ρ g.x0 - g.ρ x) / (g.x0 - x) := div_pos (by linarith) (by linarith)
    linarith
  -- strict optimality at the two weights, at equal damage
  have k1 := strictly_betterT oa hx (y := y') (by simpa using aY)
  have k2 := strictly_betterT ob hy (y := x') (by simpa using admR_eq.mpr aX)
  have e1 : g.harm y' false = g.harm x true := by unfold harm; rw [hDf, hDt, ey]; congr 1; ring
  have e2 : g.harm x' true = g.harm y false := by unfold harm; rw [hDf, hDt, ex]; congr 1; ring
  simp only [Bool.not_true, Bool.not_false] at k1 k2
  unfold pay at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  have k : g.S y' - g.S y < g.S x - g.S x' := by linarith
  -- curvature
  have c1 := later_slope hs.ρ_conc aX.1 hx.1.1 hy.1.1 aY.1 (hxx.le.trans hxy) (hxy.trans hyy.le) hxx hyy
  have c2 := later_slope hs.S_conv.neg aX.1 hx.1.1 hy.1.1 aY.1 (hxx.le.trans hxy) (hxy.trans hyy.le) hxx hyy
  simp only [Pi.neg_apply] at c2
  have c3 := h.S_mono hy.1.1 aY.1 hyy.le
  obtain ⟨δ, eδ⟩ : ∃ δ, δ = g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y := ⟨_, rfl⟩
  have hδ : 0 < δ := by linarith
  have c4 : x - x' ≤ y' - y := by
    rw [ey, ex, show g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y = δ from eδ.symm,
      show g.ρ x - (g.ρ y - (g.D.φ0 - g.D.κ)) = δ by rw [eδ]; ring] at c1
    exact le_of_mul_le_mul_left c1 hδ
  have c5 := mul_le_mul_of_nonneg_left c4 (sub_nonneg.2 c3)
  have c6 := mul_lt_mul_of_pos_right k (sub_pos.2 hyy)
  linarith

/-- **Default, repayment, default, repayment does not occur in a well-behaved market**, whatever the damage function. -/
theorem no_four_from_defaultT (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    ¬ Changes g.OnlyT 3 false := by
  rintro ⟨η, hm, h00, ho⟩
  have o0 := ho 0 (by omega)
  have o1 := ho 1 (by omega)
  have o2 := ho 2 (by omega)
  have o3 := ho 3 (by omega)
  rw [ite_eq_left (by decide)] at o0 o2
  rw [ite_eq_right (by decide)] at o1 o3
  simp only [Bool.not_false] at o1 o3
  have l01 := hm 0 1 (by omega) (by omega)
  have l12 := hm 1 2 (by omega) (by omega)
  have l23 := hm 2 3 (by omega) (by omega)
  obtain ⟨x, hx⟩ := o1.1
  obtain ⟨y, hy⟩ := o2.1
  obtain ⟨z, hz⟩ := o3.1
  refine no_onsetT h hs hκ h0 l12 o1 o2 hx hy (reversal_topT h h0 h00 l01 o0 hx).le (admT_adm h hz.1) ?_
  by_contra hc
  refine absurd (harm_strictT l23 o2 hy (by simpa using hz)) (not_lt.2 ?_)
  simp only [Bool.not_false]
  unfold harm
  refine h.G_mono ?_
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
  linarith [not_le.1 hc]

/-- **At most three changes in a well-behaved market.** -/
theorem three_changesT (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) : ¬ Changes g.OnlyT 4 true :=
  fun hc => no_four_from_defaultT h hs hκ h0 (by simpa using hc.tail)

/-- **Which patterns remain.** (1) If the debtor would default even with `φ0 - κ` less revenue than without sanctions, repayment, default, repayment is
impossible. (2) If it would repay with revenue `φ0 - κ`, default, repayment, default is impossible. (3) If both hold,
a change from repayment to default is impossible. -/
theorem finerT (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 2 true) ∧
      (g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 2 false) ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 1 true) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  obtain ⟨-, down⟩ := sets_are_intervals h hs hr h0
  have zero : ∀ {x}, g.Adm x true → g.Adm 0 true := fun {x} hx => by simpa using down 0 x (by simpa using hx) le_rfl hx.1.1
  refine ⟨?_, ?_, ?_⟩
  · rintro hA ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    obtain ⟨z, hz⟩ := o2.1
    refine no_onsetT h hs hκ h0 (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA (admT_adm h hx.1)) (admT_adm h hz.1) ?_
    by_contra hc
    refine absurd (harm_strictT (hm 1 2 (by omega) (by omega)) o1 hy (by simpa using hz)) (not_lt.2 ?_)
    simp only [Bool.not_false]
    unfold harm
    refine h.G_mono ?_
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
    linarith [not_le.1 hc]
  · rintro hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨y, hy⟩ := o2.1
    exact no_onsetT h hs hκ h0 (hm 1 2 (by omega) (by omega)) o1 o2 hx hy
      (reversal_topT h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le (zero (admT_adm h hx.1)) (bot_of h hκ hB (admT_adm h hy.1))
  · rintro hA hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    exact no_onsetT h hs hκ h0 (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA (admT_adm h hx.1)) (zero (admT_adm h hx.1)) (bot_of h hκ hB (admT_adm h hy.1))

/-- Default at a lower and repayment at a higher weight, both unique: impossible if each decision can be induced with the war budget of the other. -/
lemma no_swapT (h : g.Regular) (hf : g.Falling) (hκ : g.D.κ < g.D.φ0) {a b x y : ℝ} (hab : a < b) (oa : g.OnlyT a false) (_ob : g.OnlyT b true)
    (hy : g.OptT a y false) (hx : g.OptT b x true) (hA : (¬ g.D.Best true (g.res x + (g.D.φ0 - g.D.κ))) ∨ (g.D.Best false (g.res x + (g.D.φ0 - g.D.κ)) ∧ g.Opt b x true)) (hB : g.D.Best true (g.res y - (g.D.φ0 - g.D.κ))) :
    False := by
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  -- default leaves strictly more for the war
  have hw : g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
    by_contra hc
    refine absurd (harm_strictT hab oa hy (by simpa using hx)) (not_lt.2 ?_)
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
  have eres : g.res y' = g.res x + (g.D.φ0 - g.D.κ) := by unfold res; rw [ey]; ring
  have aX : g.Adm x' true := ⟨iX, by have : g.res x' = g.res y - (g.D.φ0 - g.D.κ) := by unfold res; rw [ex]; ring
                                     rw [this]; exact hB⟩
  have k1 := strictly_betterT oa hy (y := x') (by simpa using admR_eq.mpr aX)
  have k2 : g.pay b y' false ≤ g.pay b x true := by
    rcases hA with hn|⟨ha,hopt⟩
    · exact hx.2 _ _ (admD_eq.mpr ⟨iY,by rwa [eres]⟩)
    · exact hopt.2 _ _ ⟨iY,by rwa [eres]⟩
  have e1 : g.harm x' true = g.harm y false := by unfold harm; rw [hDf, hDt, ex]; congr 1; ring
  have e2 : g.harm y' false = g.harm x true := by unfold harm; rw [hDf, hDt, ey]; congr 1; ring
  simp only [Bool.not_false] at k1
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
lemma room_aboveT (h : g.Regular) (hκ : g.D.κ < g.D.φ0) {b c x z : ℝ} (hbc : b < c) (ob : g.OnlyT b true) (hx : g.OptT b x true) (hz : g.OptT c z false) :
    ¬ g.D.Best true (g.res x + (g.D.φ0 - g.D.κ)) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  refine (Debtor.best_strict h.debtor hr (admT_adm h hz.1).2 (m' := g.res x + (g.D.φ0 - g.D.κ)) ?_).2
  by_contra hc
  refine absurd (harm_strictT hbc ob hx (by simpa using hz)) (not_lt.2 ?_)
  simp only [Bool.not_true]
  unfold harm
  refine h.G_mono ?_
  have := not_lt.1 hc
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true] at this ⊢
  linarith


/-- At the lowest matching budget, D is strict or its virtual payoff
    remains a valid lower bound for an optimal R. -/
def MirrorLow (g : Game) : Prop :=
  g.D.Best false (g.res 0 + (g.D.φ0 - g.D.κ)) ∧
    (¬g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) ∨
      (ContinuousOn g.S (Icc 0 g.x0) ∧ Continuous g.G))

/-- With `φ0 - κ` less revenue than at a quantity that leads to default the debtor repays, if an earlier unique repayment had the larger war budget. -/
lemma room_belowT (h : g.Regular) (hκ : g.D.κ < g.D.φ0) {a b w x y : ℝ} (hab : a < b)
    (oa : g.OnlyT a true) (hw : g.OptT a w true) (hy : g.OptT b y false) (hx : x ∈ Icc 0 g.x0) (hle : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ y) :
    g.D.Best true (g.res y - (g.D.φ0 - g.D.κ)) := by
  refine best_down h hκ (admT_adm h hw.1).2 ?_ ?_
  · by_contra hc
    refine absurd (harm_strictT hab oa hw (by simpa using hy)) (not_lt.2 ?_)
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
lemma budget_fallsT (h : g.Regular) {a b x y : ℝ} (hab : a < b) (oa : g.OnlyT a false) (hy : g.OptT a y false) (hx : g.OptT b x true) :
    g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
  by_contra hc
  refine absurd (harm_strictT hab oa hy (by simpa using hx)) (not_lt.2 ?_)
  simp only [Bool.not_false]
  unfold harm
  refine h.G_mono ?_
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
  linarith [not_lt.1 hc]

/-- **The mirror classification.** Repayment, default, repayment, default is impossible. (1) If the debtor would repay with `φ0 - κ` less revenue than without
sanctions, default, repayment, default is impossible. (2) If it would default with revenue `φ0 - κ` above that of an embargo, repayment, default,
repayment is impossible. (3) If both hold, a change from default to repayment is impossible. -/
theorem fallingT (h : g.Regular) (hf : g.Falling) (hκ : g.D.κ < g.D.φ0)
    (h0 : ¬g.D.Best true (g.res g.x0)) :
    ¬ Changes g.OnlyT 3 true ∧
      (g.D.Best true (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 2 false) ∧
      (g.MirrorLow → ¬ Changes g.OnlyT 2 true) ∧
      (g.D.Best true (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.MirrorLow → ¬ Changes g.OnlyT 1 false) := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have h00 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  have low : ∀ x ∈ Icc 0 g.x0, g.ρ 0 ≤ g.ρ x := fun x hx => hf.ρ_mono.monotoneOn h00 hx hx.1
  have top : ∀ x ∈ Icc 0 g.x0, g.ρ x ≤ g.ρ g.x0 := fun x hx => hf.ρ_mono.monotoneOn hx (mem_x0 h) hx.2
  -- the premises of `no_swap` from the two properties of the debtor
  have fromLow : ∀ {b x}, g.MirrorLow → 0 ≤ b → g.OptT b x true →
      (¬ g.D.Best true (g.res x + (g.D.φ0 - g.D.κ))) ∨
      (g.D.Best false (g.res x + (g.D.φ0 - g.D.κ)) ∧ g.Opt b x true) := by
    intro b x hL he hx
    have hm : g.res 0 + (g.D.φ0 - g.D.κ) ≤ g.res x + (g.D.φ0 - g.D.κ) := by
      unfold res; linarith [low x hx.1.1]
    rcases hm.eq_or_lt with e|lt
    · rcases hL.2 with hn|⟨hs,hg⟩
      · exact Or.inl (by rwa [← e])
      · exact Or.inr ⟨Debtor.best_up h.debtor hr hL.1 hm, optT_to_opt_free_D h hs hg h0 he hx⟩
    · exact Or.inl (Debtor.best_strict h.debtor hr hL.1 lt).2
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
    exact no_swapT h hf hκ l12 o1 o2 hy hx (Or.inl (room_aboveT h hκ l23 o2 hx hz)) (room_belowT h hκ l01 o0 hw hy hx.1.1 (budget_fallsT h l12 o1 hy hx).le)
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
    exact no_swapT h hf hκ l01 o0 o1 hy hx (Or.inl (room_aboveT h hκ l12 o1 hx hz)) (fromHigh hH hx.1.1 hy.1.1 (budget_fallsT h l01 o0 hy hx).le)
  · rintro hL ⟨η, hm, he, ho⟩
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
    exact no_swapT h hf hκ l12 o1 o2 hy hx (fromLow hL (he.trans (l01.trans l12).le) hx) (room_belowT h hκ l01 o0 hw hy hx.1.1 (budget_fallsT h l12 o1 hy hx).le)
  · rintro hH hL ⟨η, hm, he, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    have l01 := hm 0 1 (by omega) (by omega)
    obtain ⟨y, hy⟩ := o0.1
    obtain ⟨x, hx⟩ := o1.1
    exact no_swapT h hf hκ l01 o0 o1 hy hx (fromLow hL (he.trans l01.le) hx) (fromHigh hH hx.1.1 hy.1.1 (budget_fallsT h l01 o0 hy hx).le)

/-- Repayment at a lower and default at a higher weight, both unique: impossible if default can leave as much and repayment as little as the other does. -/
lemma no_swap_upT (h : g.Regular) (hf : g.Rising) (hκ : g.D.κ < g.D.φ0) {a b x y z : ℝ} (hab : a < b) (oa : g.OnlyT a true) (ob : g.OnlyT b false)
    (hx : g.OptT a x true) (hy : g.OptT b y false) (top : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ g.x0) (hz : z ∈ Icc 0 g.x0)
    (bot : g.ρ z + (g.D.φ0 - g.D.κ) ≤ g.ρ y) : False := by
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  have hw : g.ρ y < g.ρ x + (g.D.φ0 - g.D.κ) := by
    by_contra hc
    refine absurd (harm_strictT hab oa hx (by simpa using hy)) (not_lt.2 ?_)
    simp only [Bool.not_true]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  obtain ⟨y', hy', ey⟩ : ∃ y' ∈ Icc y g.x0, g.ρ y' = g.ρ x + (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hy.1.1.2 (h.ρ_cont.mono (Icc_subset_Icc_left hy.1.1.1)) ⟨hw.le, top⟩
  have hzx : z < x := (hf.ρ_mono.lt_iff_lt hz hx.1.1).1 (by linarith)
  obtain ⟨x', hx', ex⟩ : ∃ x' ∈ Icc z x, g.ρ x' = g.ρ y - (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hzx.le (h.ρ_cont.mono (Icc_subset_Icc hz.1 hx.1.1.2)) ⟨by linarith, by linarith⟩
  have iY : y' ∈ Icc 0 g.x0 := ⟨hy.1.1.1.trans hy'.1, hy'.2⟩
  have iX : x' ∈ Icc 0 g.x0 := ⟨hz.1.trans hx'.1, hx'.2.trans hx.1.1.2⟩
  have aY : g.AdmT y' false := strictD_of_higher h hκ iY hy.1 (by rw [ey]; linarith)
  have aX : g.Adm x' true := ⟨iX, best_down h hκ (admT_adm h hx.1).2 (by unfold res; rw [ex]; linarith) (feasible_default h iX)⟩
  have k1 := strictly_betterT oa hx (y := y') (by simpa using aY)
  have k2 := strictly_betterT ob hy (y := x') (by simpa using admR_eq.mpr aX)
  have e1 : g.harm y' false = g.harm x true := by unfold harm; rw [hDf, hDt, ey]; congr 1; ring
  have e2 : g.harm x' true = g.harm y false := by unfold harm; rw [hDf, hDt, ex]; congr 1; ring
  simp only [Bool.not_true, Bool.not_false] at k1 k2
  unfold pay at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  have k : g.S y' - g.S y < g.S x - g.S x' := by linarith
  have q1 : x' < x := (hf.ρ_mono.lt_iff_lt iX hx.1.1).1 (by linarith)
  have q2 : y < y' := (hf.ρ_mono.lt_iff_lt hy.1.1 iY).1 (by linarith)
  have q3 : x' < y := (hf.ρ_mono.lt_iff_lt iX hy.1.1).1 (by linarith)
  have q4 : x < y' := (hf.ρ_mono.lt_iff_lt hx.1.1 iY).1 (by linarith)
  have q := hf.slope x' iX x hx.1.1 y hy.1.1 y' iY q1 q2 q3.le q4.le
  rw [ex, ey] at q
  have hδ : 0 < g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y := by linarith
  rw [show g.ρ x - (g.ρ y - (g.D.φ0 - g.D.κ)) = g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y by ring] at q
  linarith [le_of_mul_le_mul_right q hδ]

/-- **Rising surplus per unit of revenue:** the classification of `finer`, without assuming concave revenue or convex surplus. -/
theorem risingT (h : g.Regular) (hf : g.Rising) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    ¬ Changes g.OnlyT 3 false ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 2 true) ∧
      (g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 2 false) ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.OnlyT 1 true) := by
  have m0 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    have o3 := ho 3 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1 o3
    simp only [Bool.not_false] at o1 o3
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨y, hy⟩ := o2.1
    obtain ⟨z, hz⟩ := o3.1
    exact no_swap_upT h hf hκ (hm 1 2 (by omega) (by omega)) o1 o2 hx hy (reversal_topT h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le hz.1.1
      (budget_fallsT h (hm 2 3 (by omega) (by omega)) o2 hy hz).le
  · rintro hA ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    obtain ⟨z, hz⟩ := o2.1
    exact no_swap_upT h hf hκ (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA (admT_adm h hx.1)) hz.1.1
      (budget_fallsT h (hm 1 2 (by omega) (by omega)) o1 hy hz).le
  · rintro hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨y, hy⟩ := o2.1
    exact no_swap_upT h hf hκ (hm 1 2 (by omega) (by omega)) o1 o2 hx hy
      (reversal_topT h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le m0 (bot_of h hκ hB (admT_adm h hy.1))
  · rintro hA hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    exact no_swap_upT h hf hκ (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA (admT_adm h hx.1)) m0 (bot_of h hκ hB (admT_adm h hy.1))

end Game
namespace World

variable {W : World} {pf xf zf : ℝ}

/-- **One direction, at most three changes.** Default costs more now, the debtor defaults without sanctions, net revenue rises with the quantity. If the surplus per
unit of revenue rises, the outcome changes at most three times and never as D → R → D → R. If it falls, at most three times and never as R → D → R → D. If it is constant,
at most twice. Damage is any increasing function. -/
theorem one_directionT (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true) :
    ((game W xf).Rising → ¬ Changes W.OnlyT 4 true ∧ ¬ Changes W.OnlyT 4 false ∧ ¬ Changes W.OnlyT 3 false) ∧
      ((game W xf).Falling → ¬ Changes W.OnlyT 4 true ∧ ¬ Changes W.OnlyT 4 false ∧ ¬ Changes W.OnlyT 3 true) ∧
      ((game W xf).Rising → (game W xf).Falling → ∀ r, ¬ Changes W.OnlyT 3 r) := by
  have reg := game_regular h
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  simp only [changesT_iff h]
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf hf' r => ?_⟩
  · have k := (Game.risingT reg hf hκ h0').1
    exact ⟨fun c => k (by simpa using c.tail), fun c => k (c.mono (by norm_num)), k⟩
  · have k := (Game.fallingT reg hf hκ h0').1
    exact ⟨fun c => k (c.mono (by norm_num)), fun c => k (by simpa using c.tail), k⟩
  · cases r
    · exact (Game.risingT reg hf hκ h0').1
    · exact (Game.fallingT reg hf' hκ h0').1

/-- **At most three changes with concave total demand, and only as R → D → R → D**, for every increasing damage function. Default costs more than the
payment at date 0 and the debtor defaults without sanctions. -/
theorem three_changes_primitiveT (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true)
    (hT : W.ConcaveTotal pf) : ¬ Changes W.OnlyT 4 true ∧ ¬ Changes W.OnlyT 3 false := by
  have hs := shape_primitive h hT
  rw [changesT_iff h, changesT_iff h]
  rw [← free_iff h] at h0
  exact ⟨Game.three_changesT (game_regular h) hs hκ h0, Game.no_four_from_defaultT (game_regular h) hs hκ h0⟩

/-- **Which piece of R → D → R → D can occur**, by two properties of the debtor. (1) It would default even with `φ0 - κ` less oil revenue than
without sanctions: at most D → R → D. (2) It would repay with oil revenue `φ0 - κ`: at most R → D → R. (3) Both: at most one change,
from default to repayment. -/
theorem finer_primitiveT (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true) (hT : W.ConcaveTotal pf) :
    (W.D.Best false (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) → ¬ Changes W.OnlyT 2 true) ∧
      (W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ)) → ¬ Changes W.OnlyT 2 false) ∧
      (W.D.Best false (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) → W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ)) →
        ¬ Changes W.OnlyT 1 true ∧ ¬ Changes W.OnlyT 2 false) := by
  have hs := shape_primitive h hT
  simp only [changesT_iff h]
  rw [← free_iff h] at h0
  have e1 : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  have e2 : (game W xf).res 0 = W.D.y0 := by
    show W.D.y0 + (W.price 0 * 0 - W.C 0) = _
    rw [h.cost_zero]; ring
  obtain ⟨f1, f2, f3⟩ := Game.finerT (game_regular h) hs hκ h0
  rw [e1] at f1 f3
  rw [e2] at f2 f3
  exact ⟨f1, f2, fun a b => ⟨f3 a b, f2 b⟩⟩

end World

end QR01
