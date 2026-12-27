import QR01World
import QR01Bound

/-!
# Q-R01, controls: which channel does what

* a frozen oil price removes every change from default to repayment;
* if no limit raises net revenue, the costly decision is induced only if it is taken without sanctions;
* a small limit does raise net revenue of a price-taking exporter when the price responds;
* if utility is linear, revenue cancels and the decision does not depend on the policy;
* the tie rule of the financial sanctions model (repay when indifferent).
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- If the free quantity already maximises net revenue, a debtor that does not take the costly decision
without sanctions never takes it. -/
theorem no_revenue_gain (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0))
    (hρ : ∀ x ∈ Icc 0 g.x0, g.ρ x ≤ g.ρ g.x0) (x : ℝ) : ¬ g.Adm x r := fun hx =>
  h0 (Debtor.best_up h.debtor hr hx.2 (by unfold res; linarith [hρ x hx.1]))

/-- Linear utility: if both decisions are affordable at all quantities, the set of optimal decisions is the
same at all quantities. -/
theorem linear_utility {a b : ℝ} (hU : ∀ c, g.D.U c = a + b * c)
    (hf : ∀ x ∈ Icc 0 g.x0, ∀ r, g.D.Feasible r (g.res x)) {x x' : ℝ} {r : Bool} (hx : g.Adm x r) (hx' : x' ∈ Icc 0 g.x0) :
    g.Adm x' r := ⟨hx', Debtor.best_linear hU (hf x' hx' r) (hf x hx.1 (!r)) hx.2⟩

/-! ### Repay when indifferent -/

/-- Outcomes when an indifferent debtor repays. -/
def AdmT (g : Game) (x : ℝ) (r : Bool) : Prop := x ∈ Icc 0 g.x0 ∧ (if r then g.D.Best true (g.res x) else ¬ g.D.Best true (g.res x))

def OptT (g : Game) (η x : ℝ) (r : Bool) : Prop := g.AdmT x r ∧ ∀ x' r', g.AdmT x' r' → g.pay η x' r' ≤ g.pay η x r

lemma admT_adm (h : g.Regular) {x : ℝ} {r : Bool} (hx : g.AdmT x r) : g.Adm x r := by
  obtain ⟨a, b⟩ := hx
  cases r
  · simp only [Bool.false_eq_true, ite_false] at b
    exact (adm_nonempty h x a).resolve_left fun c => b c.2
  · simp only [ite_true] at b
    exact ⟨a, b⟩

/-- If the payment due is at least the date 0 cost of default, the tie rule does not matter: the optimal
sanctions are the same. -/
theorem tie_irrelevant (h : g.Regular) (hκ : g.D.φ0 ≤ g.D.κ) (hL : 0 < g.L) {η : ℝ} (hη : 0 ≤ η) (x : ℝ) (r : Bool) :
    g.OptT η x r ↔ g.Opt η x r := by
  -- at a tie repayment is strictly better for the sanctioning country
  have tie : ∀ x, x ∈ Icc 0 g.x0 → g.pay η x false + g.L ≤ g.pay η x true := by
    intro x _
    have w : g.harm x true ≤ g.harm x false := h.G_mono (by
      unfold Debtor.war Debtor.now; simp only [Bool.false_eq_true, ite_false, ite_true]; linarith)
    unfold pay claim
    simp only [Bool.false_eq_true, ite_false, ite_true]
    nlinarith [mul_le_mul_of_nonneg_left w hη]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨admT_adm h a, fun x' r' hx' => ?_⟩
    cases r'
    · by_cases ht : g.D.Best true (g.res x')
      · have := b x' true ⟨hx'.1, by simpa using ht⟩
        linarith [tie x' hx'.1]
      · exact b x' false ⟨hx'.1, by simpa using ht⟩
    · exact b x' true ⟨hx'.1, by simpa using hx'.2⟩
  · rintro ⟨a, b⟩
    refine ⟨⟨a.1, ?_⟩, fun x' r' hx' => b x' r' (admT_adm h hx')⟩
    cases r
    · simp only [Bool.false_eq_true, ite_false]
      intro ht
      have := b x true ⟨a.1, ht⟩
      linarith [tie x a.1]
    · simpa using a.2

/-- If default costs more at date 0, the debtor repays without sanctions and repays when indifferent, no
optimal sanction leads to default, at any weight: a slightly milder sanction would always be better. -/
theorem tie_no_default (h : g.Regular) (hS : StrictMonoOn g.S (Icc 0 g.x0)) (hκ : g.D.κ < g.D.φ0)
    (h0 : g.D.Best true (g.res g.x0)) {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : ¬ g.OptT η x false := by
  rintro ⟨a, b⟩
  obtain ⟨hx, hb⟩ := a
  simp only [Bool.false_eq_true, ite_false] at hb
  have hD := admT_adm h (g := g) (x := x) (r := false) ⟨hx, by simpa using hb⟩
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have hxl : x < g.x0 := lt_of_le_of_ne hx.2 fun e => hb (by rw [e]; exact h0)
  have hm : g.res g.x0 < g.res x := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · exact hb (by rw [e]; exact h0)
    · exact (Debtor.best_strict h.debtor hr hD.2 e).2 h0
  -- the first later quantity at which the debtor is willing to repay
  have hK : IsCompact ({y | g.Adm y true} ∩ Icc x g.x0) := (repay_compact h).inter isCompact_Icc
  obtain ⟨z, ⟨hz, hzI⟩, hmin⟩ := hK.exists_isMinOn ⟨g.x0, ⟨mem_x0 h, h0⟩, hx.2, le_rfl⟩ continuousOn_id
  have hz : g.Adm z true := hz
  have hxz : x < z := lt_of_le_of_ne hzI.1 fun e => hb (by rw [e]; exact hz.2)
  have hbelow : ∀ y, x ≤ y → y < z → ¬ g.D.Best true (g.res y) := fun y h1 h2 hy =>
    absurd (hmin (a := y) ⟨⟨⟨hx.1.trans h1, h2.le.trans hzI.2⟩, hy⟩, h1, h2.le.trans hzI.2⟩) (not_le.2 h2)
  have hrz : g.res z ≤ g.res x := by
    by_contra hc
    exact (Debtor.best_strict h.debtor hr hD.2 (not_le.1 hc)).2 hz.2
  -- a strict default with no more revenue at a larger quantity
  rcases hrz.eq_or_lt with e | hrz
  · exact hb (by rw [← e]; exact hz.2)
  obtain ⟨m, hm⟩ : ∃ m, m = (g.res z + g.res x) / 2 := ⟨_, rfl⟩
  have hc : ContinuousOn g.res (Icc x z) := (res_cont h).mono (Icc_subset_Icc hx.1 hzI.2)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc' hzI.1 hc (show m ∈ Icc (g.res z) (g.res x) by
    rw [hm]; constructor <;> linarith)
  have hyx : x < y := lt_of_le_of_ne hy.1 fun e => by rw [← e, hm] at ey; linarith
  have hyz : y < z := lt_of_le_of_ne hy.2 fun e => by rw [e, hm] at ey; linarith
  have hyI : y ∈ Icc 0 g.x0 := ⟨hx.1.trans hy.1, hy.2.trans hzI.2⟩
  have := b y false ⟨hyI, by simpa using hbelow y hy.1 hyz⟩
  have w : g.harm y false ≤ g.harm x false := h.G_mono (war_mono (by rw [ey, hm]; linarith))
  have s := hS hx hyI hyx
  unfold pay at this
  nlinarith [mul_le_mul_of_nonneg_left w hη]

end Game

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- The game in which the oil price stays at its value without sanctions: the exporter earns, and the
sanctioning country pays, the price `pf` whatever the limit. -/
noncomputable def frozen (W : World) (pf xf zf : ℝ) : Game where
  x0 := xf
  ρ := fun x => pf * x - W.C x
  S := fun _ => W.B zf - pf * zf
  D := W.D
  G := W.G
  L := W.claims

lemma frozen_regular (h : W.Regular pf xf zf) : (frozen W pf xf zf).Regular where
  debtor := h.debtor
  x0_nonneg := h.free.quantity.1
  ρ_cont := (continuousOn_const.mul continuousOn_id).sub (h.cost_cont.mono (Icc_subset_Icc_right (xf_cap h)))
  ρ_nonneg := by
    intro x hx
    have := profit_mono h le_rfl hx.1 hx.2
    rw [h.cost_zero] at this
    show 0 ≤ pf * x - W.C x
    linarith
  S_mono := fun _ _ _ _ _ => le_rfl
  G_mono := h.damage
  L_nonneg := mul_nonneg h.α_nonneg h.debt_nonneg

/-- **Frozen price.** With the oil price fixed at its free value the outcome never changes from default to
repayment, for every debtor; hence it changes at most once. -/
theorem frozen_once (h : W.Regular pf xf zf) :
    ¬ Changes (frozen W pf xf zf).Only 1 false ∧ ¬ Changes (frozen W pf xf zf).Only 2 true :=
  Game.changes_of_no_return fun _ _ h0 h12 o1 o2 =>
    Game.no_return_unexposed (frozen_regular h).L_nonneg (fun _ _ _ _ => rfl) h0 h12 o1 o2

/-- **Frozen price, default without sanctions.** If in addition the payment due exceeds the date 0 cost of
default and the debtor does not repay without sanctions, no limit makes it repay. -/
theorem frozen_never (h : W.Regular pf xf zf) (hκ : W.D.φ0 < W.D.κ)
    (h0 : ¬ W.D.Best true (W.D.y0 + (pf * xf - W.C xf))) (x : ℝ) : ¬ (frozen W pf xf zf).Adm x true := by
  refine Game.no_revenue_gain (frozen_regular h) (r := true) ?_ h0 (fun x hx => ?_) x
  · show W.D.now (!true) < W.D.now true
    simpa [Debtor.now] using hκ
  · have hx2 : x ≤ xf := hx.2
    have := profit_mono h hx.1 hx2 le_rfl
    show pf * x - W.C x ≤ pf * xf - W.C xf
    linarith

/-- **A small limit raises the net revenue of a price-taking exporter.** At the free quantity marginal cost
equals the price, so the first-order effect of a limit is the higher price on what is still sold. -/
theorem limit_raises_revenue (h : W.Regular pf xf zf) (hx : 0 < xf) {c' p' : ℝ}
    (hC : HasDerivWithinAt W.C c' (Iic xf) xf) (hc : c' = pf) (hP : HasDerivWithinAt W.price p' (Iic xf) xf) (hp : p' < 0) :
    ∃ x ∈ Ioo 0 xf, pf * xf - W.C xf < W.price x * x - W.C x := by
  have hd : HasDerivWithinAt (fun x => W.price x * x - W.C x) (p' * xf + W.price xf * 1 - c') (Iic xf) xf :=
    (hP.mul (hasDerivWithinAt_id xf (Iic xf))).sub hC
  rw [price_free h, hc, mul_one, add_sub_cancel_right] at hd
  have hneg : p' * xf < 0 := mul_neg_of_neg_of_pos hp hx
  have hd' := hd.mono (Iio_subset_Iic_self)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd'
  have ev := hd'.eventually (gt_mem_nhds hneg)
  have ev2 : ∀ᶠ x in nhdsWithin xf (Iio xf), x ∈ Ioo 0 xf := Ioo_mem_nhdsLT hx
  obtain ⟨x, h1, h2⟩ := (ev.and ev2).exists
  refine ⟨x, h2, ?_⟩
  rw [slope_def_field, div_neg_iff] at h1
  rcases h1 with ⟨a, _⟩ | ⟨_, b⟩
  · rw [price_free h] at a
    linarith
  · linarith [h2.2]

end World

end QR01
