import QR01World
import QR01Edge
import QR01Bound
import QR01Four
import Mathlib.Analysis.Convex.Mul

/-!
# Q-R01, the results stated for the world economy

Everything here has hypotheses on the primitives: benefit of oil, outside demand, extraction cost, debtor,
damage, claims.
-/

open Set

namespace QR01

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- `r` is an optimal decision of the debtor without sanctions. -/
def Free (W : World) (pf xf : ℝ) (r : Bool) : Prop := W.D.Best r (W.D.y0 + (pf * xf - W.C xf))

/-- Extra assumptions for exact conditions: damage strictly increasing and continuous, claims of positive value. -/
structure Strict (W : World) : Prop where
  G_strict : StrictMono W.G
  G_cont : Continuous W.G
  claims_pos : 0 < W.claims

lemma free_iff (h : W.Regular pf xf zf) (r : Bool) :
    (game W xf).D.Best r ((game W xf).res (game W xf).x0) ↔ W.Free pf xf r := by
  unfold Free Game.res game
  simp only [price_free h]

/-- The oil surplus of the sanctioning country is continuous in the quantity of exports. -/
lemma surplus_cont (h : W.Regular pf xf zf) : ContinuousOn (game W xf).S (Icc 0 xf) := by
  have key : ∀ x ∈ Icc 0 xf, ∀ y ∈ Icc 0 xf, x ≤ y →
      |(game W xf).S y - (game W xf).S x| ≤ zf * |W.price y - W.price x| := by
    intro x hx y hy hxy
    have hp := price_anti h hx hy hxy
    have bx := (price_spec h hx).2.1
    have bY := (price_spec h hy).2.1
    have s := (game_regular h).S_mono hx hy hxy
    have hz : W.bought y ≤ zf := by
      rcases (price_ge h hy).eq_or_lt with e | e
      · rw [← e] at bY; exact (h.free_unique _ bY).le
      · exact buys_antitone h.free.buys bY e
    have := bx.2 _ bY.1
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    show W.B (W.bought y) - W.price y * W.bought y - (W.B (W.bought x) - W.price x * W.bought x) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.2 hp)]
  have key' : ∀ x ∈ Icc 0 xf, ∀ y ∈ Icc 0 xf, |(game W xf).S y - (game W xf).S x| ≤ zf * |W.price y - W.price x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact key x hx y hy hxy
    · rw [abs_sub_comm, abs_sub_comm (W.price y)]; exact key y hy x hx hxy
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc := (price_cont h) x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero] at hc
  have h0 := hc.const_mul zf
  rw [mul_zero] at h0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact key' x hx y hy

lemma game_sharp (h : W.Regular pf xf zf) (hs : W.Strict) : (game W xf).Sharp where
  reg := game_regular h
  ρ_zero := by show W.price 0 * 0 - W.C 0 = 0; rw [h.cost_zero]; ring
  S_cont := surplus_cont h
  G_strict := hs.G_strict
  G_cont := hs.G_cont
  L_pos := hs.claims_pos

/-- **An optimal sanction exists at every weight.** -/
theorem exists_sanction (h : W.Regular pf xf zf) (hG : Continuous W.G) {η : ℝ} (hη : 0 ≤ η) :
    W.Out η true ∨ W.Out η false := by
  rw [out_iff h, out_iff h]
  exact Game.exists_opt (game_regular h) (surplus_cont h) hG hη

/-- **Damage falls with the weight,** whatever happens to the debt. -/
theorem damage_antitone {η₁ η₂ : ℝ} (h12 : η₁ < η₂) {q p x z q' p' x' z' : ℝ} {r r' : Bool}
    (o1 : W.Opt η₁ q p x z r) (o2 : W.Opt η₂ q' p' x' z' r') :
    W.G (W.D.war r' (W.D.y0 + (p' * x' - W.C x'))) ≤ W.G (W.D.war r (W.D.y0 + (p * x - W.C x))) := by
  have h1 := o1.2 _ _ _ _ _ o2.1
  have h2 := o2.2 _ _ _ _ _ o1.1
  unfold welfare at h1 h2
  nlinarith

lemma changes_iff (h : W.Regular pf xf zf) (n : ℕ) (r : Bool) : Changes W.Only n r ↔ Changes (game W xf).Only n r := by
  unfold Changes
  simp only [only_iff h]

/-- **Upper bounds on the number of changes** of the unique optimal outcome as the weight rises from zero. -/
theorem bounds (h : W.Regular pf xf zf) :
    -- the payment due exceeds the date 0 cost of default, repayment without sanctions: at most R → D
    (W.D.φ0 < W.D.κ → W.Free pf xf true → ¬ Changes W.Only 1 false ∧ ¬ Changes W.Only 2 true) ∧
    -- the payment due exceeds the date 0 cost of default, default without sanctions: at most D → R → D
    (W.D.φ0 < W.D.κ → ¬ W.Free pf xf true → ¬ Changes W.Only 2 true ∧ ¬ Changes W.Only 3 false) ∧
    -- default costs more at date 0, repayment without sanctions: at most R → D → R
    (W.D.κ < W.D.φ0 → ¬ W.Free pf xf false → ¬ Changes W.Only 2 false ∧ ¬ Changes W.Only 3 true) ∧
    -- equal costs at date 0: no change
    (W.D.κ = W.D.φ0 → ∀ r, ¬ Changes W.Only 1 r) := by
  have reg := game_regular h
  simp only [changes_iff h, ← free_iff h]
  refine ⟨fun hκ h0 => ?_, fun hκ h0 => ?_, fun hκ h0 => ?_, fun hκ r => ?_⟩
  · refine Game.changes_no_return reg (r := true) ?_ h0 ?_
    · simpa [Debtor.now, game] using hκ
    · have := reg.L_nonneg
      simpa [Game.claim] using this
  · refine Game.changes_interval reg (r := true) ?_ h0
    simpa [Debtor.now, game] using hκ
  · refine Game.changes_interval reg (r := false) ?_ h0
    simpa [Debtor.now, game] using hκ
  · rintro ⟨η, -, -, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    exact Game.equal_costs reg hκ r o0 o1

/-- One decision is cheaper at both dates: the outcome is the same for every policy and every weight. -/
theorem one_cheaper (h : W.Regular pf xf zf) {r : Bool} (h0 : W.D.now r ≤ W.D.now (!r)) (h1 : W.D.later r ≤ W.D.later (!r))
    (hs : W.D.now r < W.D.now (!r) ∨ W.D.later r < W.D.later (!r)) (η : ℝ) : ¬ W.Out η (!r) := by
  rw [out_iff h]
  rintro ⟨x, a, -⟩
  have hf : W.D.Feasible r ((game W xf).res x) := by
    have := a.2.1
    unfold Debtor.Feasible Debtor.war at this ⊢
    change W.D.fl ≤ (game W xf).res x - W.D.now (!r) at this
    linarith
  exact (Debtor.best_cheaper h.debtor h0 h1 hs hf).2 a.2

/-- Total demand for the exporter's oil, purchases of the sanctioning country plus net demand of the others, is concave in the price
over the range of prices that a limit can bring about. -/
def ConcaveTotal (W : World) (pf : ℝ) : Prop :=
  ∀ p₁ p₂ a b z₁ z₂ z, p₁ ∈ Icc pf (W.price 0) → p₂ ∈ Icc pf (W.price 0) → 0 ≤ a → 0 ≤ b → a + b = 1 →
    W.Buys p₁ z₁ → W.Buys p₂ z₂ → W.Buys (a * p₁ + b * p₂) z → a * (z₁ + W.E p₁) + b * (z₂ + W.E p₂) ≤ z + W.E (a * p₁ + b * p₂)

/-- A special case: purchases that do not react to the price in that range, and concave demand of the others. -/
lemma concaveTotal_of_inelastic (hp : 0 < pf) (hz : ∀ p z, pf ≤ p → p ≤ W.price 0 → W.Buys p z → z = zf) (hE : ConcaveOn ℝ (Ioi 0) W.E) :
    W.ConcaveTotal pf := by
  intro p₁ p₂ a b z₁ z₂ z h1 h2 ha hb hab b1 b2 b3
  have h3 : a * p₁ + b * p₂ ∈ Icc pf (W.price 0) := by simpa using convex_Icc pf (W.price 0) h1 h2 ha hb hab
  rw [hz _ _ h1.1 h1.2 b1, hz _ _ h2.1 h2.2 b2, hz _ _ h3.1 h3.2 b3]
  have := hE.2 (show p₁ ∈ Ioi 0 from hp.trans_le h1.1) (show p₂ ∈ Ioi 0 from hp.trans_le h2.1) ha hb hab
  simp only [smul_eq_mul] at this
  have e : b = 1 - a := by linarith
  subst e; linarith

/-- **Well-behaved primitives give a well-behaved reduced game.** Total demand is concave in the price and extraction cost is
convex. Then net revenue is concave and the oil surplus convex in
the quantity, whatever the sanctioning country's benefit from oil. -/
lemma shape_primitive (h : W.Regular pf xf zf) (hT : W.ConcaveTotal pf) : (game W xf).Shape := by
  have h0I : (0:ℝ) ∈ Icc 0 xf := ⟨le_rfl, h.free.quantity.1⟩
  have rng : ∀ x ∈ Icc 0 xf, W.price x ∈ Icc pf (W.price 0) := fun x hx => ⟨price_ge h hx, price_anti h h0I hx hx.1⟩
  -- the inverse of total demand is concave
  have hP : ConcaveOn ℝ (Icc 0 xf) W.price := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hm : a • x + b • y ∈ Icc 0 xf := convex_Icc _ _ hx hy ha hb hab
    obtain ⟨px, bx, cx⟩ := price_spec h hx
    obtain ⟨py, bY, cy⟩ := price_spec h hy
    obtain ⟨pm, bm, cm⟩ := price_spec h hm
    have hpos : 0 < a * W.price x + b * W.price y := (convex_Ioi (0:ℝ)) px py ha hb hab
    obtain ⟨z, hz⟩ := h.purchase _ hpos
    have hc := hT _ _ a b _ _ z (rng x hx) (rng y hy) ha hb hab bx bY hz
    rw [cx, cy] at hc
    exact price_le h.others pm bm hz (by rw [cm]; exact hc)
  have hid : ConcaveOn ℝ (Icc 0 xf) (id : ℝ → ℝ) := concaveOn_id (convex_Icc _ _)
  have hav : AntivaryOn W.price id (Icc 0 xf) := by
    intro x hx y hy hxy
    exact price_anti h hx hy (le_of_lt hxy)
  have hρ : ConcaveOn ℝ (Icc 0 xf) (fun x => W.price x * x - W.C x) :=
    (hP.mul hid (fun x hx => (price_spec h hx).1.le) (fun x hx => hx.1) hav).sub
      (h.cost_convex.subset (Icc_subset_Icc_right (xf_cap h)) (convex_Icc _ _))
  -- the surplus is the best value of buying at the given price, a convex and decreasing function of the price
  have hS : ConvexOn ℝ (Icc 0 xf) (game W xf).S := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hm : a • x + b • y ∈ Icc 0 xf := convex_Icc _ _ hx hy ha hb hab
    obtain ⟨-, bx, -⟩ := price_spec h hx
    obtain ⟨-, bY, -⟩ := price_spec h hy
    obtain ⟨-, bm, -⟩ := price_spec h hm
    have c1 := bx.2 _ bm.1
    have c2 := bY.2 _ bm.1
    have c3 : a * W.price x + b * W.price y ≤ W.price (a • x + b • y) := hP.2 hx hy ha hb hab
    have c4 := mul_le_mul_of_nonneg_right c3 bm.1
    show W.B (W.bought (a • x + b • y)) - W.price (a • x + b • y) * W.bought (a • x + b • y) ≤
      a • (W.B (W.bought x) - W.price x * W.bought x) + b • (W.B (W.bought y) - W.price y * W.bought y)
    simp only [smul_eq_mul]
    simp only [smul_eq_mul] at c1 c2 c4
    have d1 := mul_le_mul_of_nonneg_left c1 ha
    have d2 := mul_le_mul_of_nonneg_left c2 hb
    have e : b = 1 - a := by linarith
    subst e; linarith
  exact ⟨hρ, hS⟩

/-- **At most three changes with concave total demand, and only as R → D → R → D**, for every increasing damage function. Default costs more than the
payment at date 0 and the debtor defaults without sanctions. -/
theorem three_changes_primitive (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true)
    (hT : W.ConcaveTotal pf) : ¬ Changes W.Only 4 true ∧ ¬ Changes W.Only 3 false := by
  have hs := shape_primitive h hT
  rw [changes_iff h, changes_iff h]
  rw [← free_iff h] at h0
  exact ⟨Game.three_changes (game_regular h) hs hκ h0, Game.no_four_from_default (game_regular h) hs hκ h0⟩

/-- **Which piece of R → D → R → D can occur**, by two properties of the debtor. (1) It would default even with `φ0 - κ` less oil revenue than
without sanctions: at most D → R → D. (2) It would repay with oil revenue `φ0 - κ`: at most R → D → R. (3) Both: at most one change,
from default to repayment. -/
theorem finer_primitive (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true) (hT : W.ConcaveTotal pf) :
    (W.D.Best false (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) → ¬ Changes W.Only 2 true) ∧
      (W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ)) → ¬ Changes W.Only 2 false) ∧
      (W.D.Best false (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) → W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ)) →
        ¬ Changes W.Only 1 true ∧ ¬ Changes W.Only 2 false) := by
  have hs := shape_primitive h hT
  simp only [changes_iff h]
  rw [← free_iff h] at h0
  have e1 : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  have e2 : (game W xf).res 0 = W.D.y0 := by
    show W.D.y0 + (W.price 0 * 0 - W.C 0) = _
    rw [h.cost_zero]; ring
  obtain ⟨f1, f2, f3⟩ := Game.finer (game_regular h) hs hκ h0
  rw [e1] at f1 f3
  rw [e2] at f2 f3
  exact ⟨f1, f2, fun a b => ⟨f3 a b, f2 b⟩⟩

end World

end QR01
