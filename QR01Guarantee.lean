import QR01Split
import QR01Patterns

/-!
# Q-R01, the exact condition written with the debtor's data

The condition of `guaranteed_iff` in the two cases, when some limit induces repayment.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- Payment due above the date 0 cost of default: the condition holds exactly if the debtor would still be willing to default without
sanctions if its revenue were higher by the cost difference `κ - φ0`. -/
lemma condition_front (h : g.Regular) (hκ : g.D.φ0 < g.D.κ) (h0 : ¬ g.D.Best true (g.res g.x0))
    (hfl : g.D.fl < g.D.war false (g.res g.x0)) (he : ∃ y, g.Adm y true) :
    (∀ y, g.Adm y true → g.D.war false (g.res g.x0) ≤ g.D.war true (g.res y)) ↔ g.D.Best false (g.res g.x0 + (g.D.κ - g.D.φ0)) := by
  have hr : g.D.now (!true) < g.D.now true := by simpa [Debtor.now] using hκ
  have hw : ∀ y, (g.D.war false (g.res g.x0) ≤ g.D.war true (g.res y) ↔ g.res g.x0 + (g.D.κ - g.D.φ0) ≤ g.res y) := by
    intro y
    simp only [Debtor.war, Debtor.now, Bool.false_eq_true, ite_false, ite_true]
    constructor <;> intro H <;> linarith
  constructor
  · intro H
    -- at the largest quantity that induces repayment the debtor is indifferent
    obtain ⟨u, hu, hmax⟩ := (repay_compact h).exists_isMaxOn he continuousOn_id
    have hu : g.Adm u true := hu
    have hux : u < g.x0 := lt_of_le_of_ne hu.1.2 fun e => h0 (by rw [← e]; exact hu.2)
    have ht := (hw u).1 (H u hu)
    have hf : g.D.Feasible false (g.res g.x0 + (g.D.κ - g.D.φ0)) := by
      have := feasible_default h (mem_x0 h)
      unfold Debtor.Feasible Debtor.war at this ⊢
      linarith
    by_contra hn
    have hR : g.D.Best true (g.res g.x0 + (g.D.κ - g.D.φ0)) := (Debtor.best_or _ (Or.inr hf)).resolve_right hn
    rcases ht.eq_or_lt with e | e
    · -- `u` is a limit of quantities that lead to default, and repayment is not at the limit of what is affordable
      have hD : g.Adm u false := by
        have hcl := (default_compact h).isClosed
        have hu' : u ∈ closure (Ioc u g.x0) := by rw [closure_Ioc hux.ne]; exact ⟨le_rfl, hux.le⟩
        have : u ∈ {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)} := by
          refine hcl.closure_subset_iff.2 (fun x hx => ?_) hu'
          have hx' : x ∈ Icc 0 g.x0 := ⟨hu.1.1.trans hx.1.le, hx.2⟩
          exact Or.inl ((adm_nonempty h x hx').resolve_left fun hR => absurd (hmax hR) (not_le.2 hx.1))
        refine this.resolve_right fun k => ?_
        have k2 := k.2
        rw [← e] at k2
        simp only [Debtor.war, Debtor.now, Bool.false_eq_true, ite_false, ite_true] at k2 hfl
        linarith
      rw [e] at hn
      exact hn hD.2
    · -- otherwise repayment would be induced by a larger quantity than `u`
      obtain ⟨z, hz, ez⟩ := exists_quantity h hu.1 (m := g.res g.x0 + (g.D.κ - g.D.φ0)) (by
        rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, e.le⟩)
      have hzu : z ≤ u := hmax (show g.Adm z true from ⟨⟨hu.1.1.trans hz.1, hz.2⟩, by rw [ez]; exact hR⟩)
      have : z = u := le_antisymm hzu hz.1
      rw [this] at ez
      linarith
  · intro H y hy
    rw [hw]
    by_contra hc
    exact (Debtor.best_strict h.debtor hr hy.2 (not_le.1 hc)).2 H

end Game

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- **When is a reversal ruled out, whoever imports the oil? Payment due above the date 0 cost of default.** Exactly if the debtor would still be willing
to default without sanctions after a gift of `κ - φ0`. (`hfl`: default without sanctions leaves more than the minimum `fl`.) -/
theorem guaranteed_front (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) (hκ : W.D.φ0 < W.D.κ)
    (hfl : W.D.fl < W.D.war false (W.D.y0 + (pf * xf - W.C xf))) (he : ∃ y, (game W xf).Adm y true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.Only 1 false) ↔
      W.D.Best false (W.D.y0 + (pf * xf - W.C xf) + (W.D.κ - W.D.φ0)) := by
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  have eres : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  have := Game.condition_front (game_regular h) hκ h0' (by rw [eres]; exact hfl) he
  rw [eres] at this
  exact (guaranteed_iff h hu hGs hGc hB h0).trans this

/-- **Payment due below the date 0 cost of default.** Exactly if net oil revenue without sanctions is at most the cost difference `φ0 - κ`. -/
theorem guaranteed_back (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) (hκ : W.D.κ < W.D.φ0) (he : ∃ y, (game W xf).Adm y true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.Only 1 false) ↔ pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ := by
  have eρ : (game W xf).ρ (game W xf).x0 = pf * xf - W.C xf := by
    show W.price xf * xf - W.C xf = _
    rw [price_free h]
  have eres : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (game W xf).ρ (game W xf).x0 = _
    rw [eρ]
  have hρ0 : (game W xf).ρ 0 = 0 := by show W.price 0 * 0 - W.C 0 = 0; rw [h.cost_zero]; ring
  have := Game.condition_back (game_regular h) hρ0 hκ he
  rw [eres, eρ] at this
  exact (guaranteed_iff h hu hGs hGc hB h0).trans this

end World

namespace Lin

variable {l : Lin}

/-- In the linear examples the sanctioning country buys one unit at every relevant price. -/
lemma single (h : l.Ok) : l.world.SingleDemand (l.A - l.cap) := by
  have h0 := h.cap0; have hA := h.capA
  have reg := world_regular h
  have hp : l.world.price 0 = l.A := (World.price_unique reg ⟨le_rfl, h0.le⟩ (by linarith)
    ((buys_iff h (by linarith) le_rfl 1).2 rfl) (by show 1 + (l.A - l.A - 1) = 0; ring)).symm
  intro p z z' hr hz hz'
  rw [hp] at hr
  have p0 : 0 < p := by linarith [hr.1]
  rw [(buys_iff h p0 hr.2 z).1 hz, (buys_iff h p0 hr.2 z').1 hz']

/-- A variant of `front` in which repayment costs only `1/2` more now than default. -/
noncomputable def light (α : ℝ) : Lin := ⟨4, 3, 1 / 4, 1 / 2, 1 / 4, 15 / 4, 1, 1 / 8, α⟩

lemma light_ok {α : ℝ} (h : 0 ≤ α) : (light α).Ok := by
  constructor <;> norm_num [light]
  exact h

/-- **Both sides of the condition occur.** Same oil market, same revenue threshold `15/4`, same resources: with cost difference `1/2` no division of
demand and debt gives a change from default to repayment; with cost difference `2` some division does. In both cases the
debtor defaults without sanctions and a limit can make it repay. -/
theorem guarantee_examples :
    (¬ (light 1).world.Free 1 3 true ∧ (∃ y, (World.game (light 1).world 3).Adm y true) ∧
      ∀ W' zf', W'.Regular 1 3 zf' → World.Division (light 1).world W' 1 → ¬ Changes W'.Only 1 false) ∧
    (¬ (front 1).world.Free 1 3 true ∧ (∃ y, (World.game (front 1).world 3).Adm y true) ∧
      ∃ W' zf', W'.Regular 1 3 zf' ∧ World.Division (front 1).world W' 1 ∧ Changes W'.Only 1 false) := by
  have ok1 := light_ok (α := 1) zero_le_one
  have ok2 := front_ok (α := 1) zero_le_one
  have reg1 := world_regular ok1
  have reg2 := world_regular ok2
  have s1 := single ok1
  have s2 := single ok2
  have x1 : (light 1).A - (light 1).cap = 1 := by norm_num [light]
  have x2 : (front 1).A - (front 1).cap = 1 := by norm_num [front]
  rw [x1] at reg1 s1
  rw [x2] at reg2 s2
  change (light 1).world.Regular 1 3 1 at reg1
  change (front 1).world.Regular 1 3 1 at reg2
  have p1 : (light 1).world.price 2 = 2 := (World.price_unique reg1 ⟨by norm_num, by norm_num [light]⟩ two_pos
    ((buys_iff ok1 two_pos (by norm_num [light]) 1).2 rfl) (by show 1 + (4 - 2 - 1) = (2:ℝ); norm_num)).symm
  have p2 : (front 1).world.price 2 = 2 := (World.price_unique reg2 ⟨by norm_num, by norm_num [front]⟩ two_pos
    ((buys_iff ok2 two_pos (by norm_num [front]) 1).2 rfl) (by show 1 + (4 - 2 - 1) = (2:ℝ); norm_num)).symm
  have n1 : ¬ (light 1).world.Free 1 3 true := by
    rw [← World.free_iff reg1]
    show ¬ (light 1).debtor.Best true ((light 1).debtor.y0 + ((light 1).world.price 3 * 3 - 0))
    rw [show (light 1).world.price 3 = 1 from World.price_free reg1, best_iff ok1 (by norm_num)]
    norm_num [light]
  have n2 : ¬ (front 1).world.Free 1 3 true := by
    rw [← World.free_iff reg2]
    show ¬ (front 1).debtor.Best true ((front 1).debtor.y0 + ((front 1).world.price 3 * 3 - 0))
    rw [show (front 1).world.price 3 = 1 from World.price_free reg2, best_iff ok2 (by norm_num)]
    norm_num [front]
  have e1 : (World.game (light 1).world 3).Adm 2 true := by
    refine ⟨⟨by norm_num, by show (2:ℝ) ≤ 3; norm_num⟩, ?_⟩
    show (light 1).debtor.Best true ((light 1).debtor.y0 + ((light 1).world.price 2 * 2 - 0))
    rw [p1, best_iff ok1 (by norm_num)]; norm_num [light]
  have e2 : (World.game (front 1).world 3).Adm 2 true := by
    refine ⟨⟨by norm_num, by show (2:ℝ) ≤ 3; norm_num⟩, ?_⟩
    show (front 1).debtor.Best true ((front 1).debtor.y0 + ((front 1).world.price 2 * 2 - 0))
    rw [p2, best_iff ok2 (by norm_num)]; norm_num [front]
  have g1 := World.guaranteed_front reg1 s1 strictMono_id continuous_id (by norm_num [world, debtor, light]) n1
    (by norm_num [world, debtor, light]) (by norm_num [world, debtor, light, Debtor.war, Debtor.now]) ⟨2, e1⟩
  have g2 := World.guaranteed_front reg2 s2 strictMono_id continuous_id (by norm_num [world, debtor, front]) n2
    (by norm_num [world, debtor, front]) (by norm_num [world, debtor, front, Debtor.war, Debtor.now]) ⟨2, e2⟩
  refine ⟨⟨n1, ⟨2, e1⟩, g1.2 ?_⟩, n2, ⟨2, e2⟩, ?_⟩
  · have := (best_iff ok1 (v := 7 / 2) (by norm_num) false).2 (by norm_num [light])
    have e : (light 1).world.D.y0 + (1 * 3 - (light 1).world.C 3) + ((light 1).world.D.κ - (light 1).world.D.φ0) =
        (light 1).debtor.y0 + 7 / 2 := by
      show (light 1).debtor.y0 + (1 * 3 - 0) + ((1 / 4 + 1 / 2) - 1 / 4) = _
      ring
    rw [e]; exact this
  · by_contra hn
    push Not at hn
    have h1 := g2.1 hn
    have e : (front 1).world.D.y0 + (1 * 3 - (front 1).world.C 3) + ((front 1).world.D.κ - (front 1).world.D.φ0) =
        (front 1).debtor.y0 + 5 := by
      show (front 1).debtor.y0 + (1 * 3 - 0) + ((1 / 4 + 2) - 1 / 4) = _
      ring
    rw [e] at h1
    have h2 : (front 1).debtor.Best false ((front 1).debtor.y0 + 5) := h1
    have := (best_iff ok2 (v := 5) (by norm_num) false).1 h2
    norm_num [front] at this

end Lin

end QR01
