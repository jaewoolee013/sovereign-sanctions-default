import QR01Bound
import Mathlib.Analysis.Convex.Slope

/-!
# Q-R01, well-behaved markets: at most three changes, for every increasing damage function

Default costs more than the payment at date 0 and the debtor defaults without sanctions. Net revenue is concave and the oil surplus convex in the
quantity. Then the only possible patterns are the pieces of repayment, default, repayment, default. Two properties of the
debtor say which piece.

The reason: a repaying debtor keeps `φ0 - κ` more for the war than a defaulting one with the same revenue. If at the lower weight repayment and
at the higher weight default is the outcome, repayment leaves more for the war. Then exchange the two war budgets
between the two decisions. The surplus gained from default is taken at larger quantities, where a unit of revenue brings more
surplus, so one of the two outcomes was not the best.
-/

open Set

namespace QR01

/-- A concave function rises less over an interval further to the right. -/
lemma later_slope {G : ℝ → ℝ} {T : Set ℝ} (hG : ConcaveOn ℝ T G) {p q r s : ℝ} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (h1 : p ≤ r) (h2 : q ≤ s) (hpq : p < q) (hrs : r < s) : (G s - G r) * (q - p) ≤ (G q - G p) * (s - r) := by
  have a1 := hG.neg.secant_mono hp hq hs hpq.ne' (hpq.trans_le h2).ne' h2
  have a2 := hG.neg.secant_mono hs hp hr (hpq.trans_le h2).ne hrs.ne h1
  simp only [Pi.neg_apply] at a1 a2
  have hsp : 0 < s - p := by linarith
  rw [div_le_div_iff₀ (sub_pos.2 hpq) hsp] at a1
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (-G r - -G s), div_le_div_iff₀ (by linarith) (by linarith)] at a2
  refine le_of_mul_le_mul_right ?_ hsp
  linear_combination (s - r) * a1 + (q - p) * a2

namespace Game

variable {g : Game}

/-- With a unique outcome every play with the other outcome is strictly worse than an optimal play. -/
lemma strictly_better {t x y : ℝ} {r : Bool} (ho : g.Only t r) (hx : g.Opt t x r) (hy : g.Adm y (!r)) : g.pay t y (!r) < g.pay t x r := by
  by_contra hc
  exact ho.2 ⟨y, hy, fun x' r' hx' => (hx.2 _ _ hx').trans (not_lt.1 hc)⟩

/-- When the outcome changes, damage falls strictly. -/
lemma harm_strict {a b x y : ℝ} {r : Bool} (hab : a < b) (oa : g.Only a r) (hx : g.Opt a x r) (hy : g.Opt b y (!r)) :
    g.harm y (!r) < g.harm x r := by
  refine lt_of_le_of_ne (harm_antitone hab hx hy) fun e => ?_
  have k1 := strictly_better oa hx hy.1
  have k2 := hy.2 _ _ hx.1
  unfold pay at k1 k2
  rw [e] at k1 k2
  linarith

/-- Repayment at a lower and default at a higher weight, both unique: impossible if default can leave as much for the war as repayment does and repayment as
little as default does. -/
lemma no_onset (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) {a b x y z : ℝ}
    (hab : a < b) (oa : g.Only a true) (ob : g.Only b false) (hx : g.Opt a x true) (hy : g.Opt b y false)
    (top : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ g.x0) (hz : g.Adm z true) (bot : g.ρ z + (g.D.φ0 - g.D.κ) ≤ g.ρ y) : False := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  obtain ⟨up, down⟩ := sets_are_intervals h hs hr h0
  have hx0 := mem_x0 h
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  -- repayment leaves strictly more for the war
  have hw : g.ρ y < g.ρ x + (g.D.φ0 - g.D.κ) := by
    by_contra hc
    refine absurd (harm_strict hab oa hx (by simpa using hy)) (not_lt.2 ?_)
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
  have aY : g.Adm y' false := up y y' hy.1 hy'.1 hy'.2
  have aX : g.Adm x' true := by simpa using down x' x (by simpa using hx.1) (hz.1.1.trans hx'.1) hx'.2
  have hyy : y < y' := lt_of_le_of_ne hy'.1 fun e => by rw [← e] at ey; linarith
  have hxx : x' < x := lt_of_le_of_ne hx'.2 fun e => by rw [e] at ex; linarith
  -- repayment happens at smaller quantities than default
  have hxy : x ≤ y := by
    by_contra hc
    have hlt := not_le.1 hc
    have e1 : g.ρ x ≤ g.ρ y := by
      by_contra hn
      exact (Debtor.best_strict h.debtor hr hy.1.2 (show g.res y < g.res x by unfold res; linarith [not_le.1 hn])).2 (by simpa using hx.1.2)
    have hxl : x < g.x0 := lt_of_le_of_ne hx.1.1.2 fun e => by rw [e] at top; linarith
    have := hs.ρ_conc.slope_anti_adjacent hy.1.1 hx0 hlt hxl
    have c1 : (g.ρ x - g.ρ y) / (x - y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have c2 : 0 < (g.ρ g.x0 - g.ρ x) / (g.x0 - x) := div_pos (by linarith) (by linarith)
    linarith
  -- strict optimality at the two weights, at equal damage
  have k1 := strictly_better oa hx (y := y') (by simpa using aY)
  have k2 := strictly_better ob hy (y := x') (by simpa using aX)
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

/-- Default at a lower and repayment at a higher weight: default without sanctions leaves more for the war than that repayment. -/
lemma reversal_top (h : g.Regular) (h0 : ¬ g.D.Best true (g.res g.x0)) {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (oa : g.Only a false)
    (hx : g.Opt b x true) : g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ g.x0 := by
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  have key : ∀ y, g.Opt a y false → g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
    intro y hy
    by_contra hc
    refine absurd (harm_strict hab oa hy (by simpa using hx)) (not_lt.2 ?_)
    simp only [Bool.not_false]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  obtain ⟨y, hy⟩ := oa.1
  rcases le_total (g.ρ y) (g.ρ g.x0) with c | c
  · exact (key y hy).trans_le c
  · refine key g.x0 ⟨by simpa using adm_other h (r := true) (mem_x0 h) h0, fun x' r' hx' => (hy.2 _ _ hx').trans ?_⟩
    have c1 := h.S_mono hy.1.1 (mem_x0 h) hy.1.1.2
    have c2 : g.harm g.x0 false ≤ g.harm y false := h.G_mono (by rw [hDf, hDf]; linarith)
    unfold pay
    nlinarith [mul_le_mul_of_nonneg_left c2 ha]

/-- **Default, repayment, default, repayment does not occur in a well-behaved market**, whatever the damage function. -/
theorem no_four_from_default (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    ¬ Changes g.Only 3 false := by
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
  refine no_onset h hs hκ h0 l12 o1 o2 hx hy (reversal_top h h0 h00 l01 o0 hx).le hz.1 ?_
  by_contra hc
  refine absurd (harm_strict l23 o2 hy (by simpa using hz)) (not_lt.2 ?_)
  simp only [Bool.not_false]
  unfold harm
  refine h.G_mono ?_
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
  linarith [not_le.1 hc]

/-- **At most three changes in a well-behaved market.** -/
theorem three_changes (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) : ¬ Changes g.Only 4 true :=
  fun hc => no_four_from_default h hs hκ h0 (by simpa using hc.tail)

/-- If the debtor would default even with `φ0 - κ` less revenue than without sanctions, every repayment satisfies the first premise of `no_onset`. -/
lemma top_of (h : g.Regular) (hκ : g.D.κ < g.D.φ0) (hA : g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ))) {x : ℝ} (hx : g.Adm x true) :
    g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ g.x0 := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  by_contra hc
  have hlt : g.res g.x0 - (g.D.φ0 - g.D.κ) < g.res x := by unfold res; linarith [not_le.1 hc]
  exact (Debtor.best_strict h.debtor hr hA hlt).2 (by simpa using hx.2)

/-- If the debtor would repay with revenue `φ0 - κ`, every default satisfies the second premise. -/
lemma bot_of (h : g.Regular) (hκ : g.D.κ < g.D.φ0) (hB : g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ))) {y : ℝ} (hy : g.Adm y false) :
    g.ρ 0 + (g.D.φ0 - g.D.κ) ≤ g.ρ y := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  by_contra hc
  have hlt : g.res y < g.res 0 + (g.D.φ0 - g.D.κ) := by unfold res; linarith [not_le.1 hc]
  exact (Debtor.best_strict h.debtor hr hy.2 hlt).2 (by simpa using hB)

/-- **Which patterns remain.** (1) If the debtor would default even with `φ0 - κ` less revenue than without sanctions, repayment, default, repayment is
impossible. (2) If it would repay with revenue `φ0 - κ`, default, repayment, default is impossible. (3) If both hold,
a change from repayment to default is impossible. -/
theorem finer (h : g.Regular) (hs : g.Shape) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 true) ∧
      (g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 false) ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 1 true) := by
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
    refine no_onset h hs hκ h0 (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA hx.1) hz.1 ?_
    by_contra hc
    refine absurd (harm_strict (hm 1 2 (by omega) (by omega)) o1 hy (by simpa using hz)) (not_lt.2 ?_)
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
    exact no_onset h hs hκ h0 (hm 1 2 (by omega) (by omega)) o1 o2 hx hy
      (reversal_top h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le (zero hx.1) (bot_of h hκ hB hy.1)
  · rintro hA hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    exact no_onset h hs hκ h0 (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA hx.1) (zero hx.1) (bot_of h hκ hB hy.1)

end Game

end QR01
