import QR01Game

/-!
# Q-R01, the world economy: oil market, debtor, sanctioning country

The primitives are the benefit of oil in the sanctioning country, the net demand of all other
countries, the extraction cost of the exporter, the debtor and the weight-free damage function. The
policy is an upper limit `q` on oil exports. The oil price clears the market. The reduced game of
`QR01Game` is derived here.
-/

open Set

namespace QR01

/-- Primitives. `B z` is the benefit of using `z` units of oil in the sanctioning country, `E p` the net
demand of all other countries at price `p` (negative when they are net suppliers), `C x` the cost of
extracting `x`, `cap` the capacity of the exporter. `α` is the share of the debt held in the sanctioning
country and `βh` its discount factor. -/
structure World where
  B : ℝ → ℝ
  E : ℝ → ℝ
  C : ℝ → ℝ
  cap : ℝ
  D : Debtor
  G : ℝ → ℝ
  α : ℝ
  βh : ℝ

namespace World

variable (W : World)

/-- `z` is an optimal purchase of the sanctioning country at price `p`. -/
def Buys (p z : ℝ) : Prop := 0 ≤ z ∧ ∀ z', 0 ≤ z' → W.B z' - p * z' ≤ W.B z - p * z

/-- Oil market equilibrium under the export limit `q`: a positive price `p`, exports `x` that maximise the
profit of the price-taking exporter within capacity and the limit, purchases `z`, and market clearing. -/
structure Equil (q p x z : ℝ) : Prop where
  price : 0 < p
  quantity : x ∈ Icc 0 (min q W.cap)
  supply : ∀ x' ∈ Icc 0 (min q W.cap), p * x' - W.C x' ≤ p * x - W.C x
  buys : W.Buys p z
  clear : z + W.E p = x

/-- Value at date 0 of the claims of the sanctioning country if the debt is honoured. -/
def claims : ℝ := W.α * (W.D.κ + W.βh * W.D.B)

/-- What can happen after the limit `q`: a market equilibrium and an optimal decision of the debtor, whose
gross resources are other income plus oil revenue net of cost. -/
structure Play (q p x z : ℝ) (r : Bool) : Prop where
  limit : 0 ≤ q
  market : W.Equil q p x z
  debt : W.D.Best r (W.D.y0 + (p * x - W.C x))

/-- Welfare of the sanctioning country: benefit of oil net of the import bill, debt service received, minus
`η` times the damage done with the resources that the debtor has left. -/
def welfare (η p x z : ℝ) (r : Bool) : ℝ :=
  W.B z - p * z + (if r then W.claims else 0) - η * W.G (W.D.war r (W.D.y0 + (p * x - W.C x)))

/-- An optimal sanction together with what follows from it. -/
def Opt (η q p x z : ℝ) (r : Bool) : Prop :=
  W.Play q p x z r ∧ ∀ q' p' x' z' r', W.Play q' p' x' z' r' → W.welfare η p' x' z' r' ≤ W.welfare η p x z r

/-- Some optimal sanction leads to `r`. -/
def Out (η : ℝ) (r : Bool) : Prop := ∃ q p x z, W.Opt η q p x z r

/-- There is an optimal sanction and all of them lead to `r`. -/
def Only (η : ℝ) (r : Bool) : Prop := W.Out η r ∧ ¬ W.Out η (!r)

/-- Standing assumptions. `(pf, xf, zf)` is a market equilibrium without sanctions, with a unique purchase at
that price. Purchases are possible at every positive price, and every smaller quantity of exports is
absorbed at some positive price (in particular there is a choke price). -/
structure Regular (pf xf zf : ℝ) : Prop where
  debtor : W.D.Regular
  cost_convex : ConvexOn ℝ (Icc 0 W.cap) W.C
  cost_cont : ContinuousOn W.C (Icc 0 W.cap)
  cost_zero : W.C 0 = 0
  others : StrictAntiOn W.E (Ioi 0)
  free : W.Equil W.cap pf xf zf
  free_unique : ∀ z, W.Buys pf z → z = zf
  purchase : ∀ p, 0 < p → ∃ z, W.Buys p z
  absorb : ∀ x ∈ Icc 0 xf, ∃ p z, 0 < p ∧ W.Buys p z ∧ z + W.E p = x
  damage : Monotone W.G
  α_nonneg : 0 ≤ W.α
  debt_nonneg : 0 ≤ W.D.κ + W.βh * W.D.B

variable {W}

/-- The law of demand for the sanctioning country, from optimal purchases alone. -/
lemma buys_antitone {p p' z z' : ℝ} (h : W.Buys p z) (h' : W.Buys p' z') (hp : p < p') : z' ≤ z := by
  have h1 := h.2 z' h'.1
  have h2 := h'.2 z h.1
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 (not_le.1 hc))]

/-- Total demand for the exporter's oil falls strictly with the price. -/
lemma demand_strict (hE : StrictAntiOn W.E (Ioi 0)) {p p' z z' : ℝ} (hp0 : 0 < p) (h : W.Buys p z) (h' : W.Buys p' z')
    (hp : p < p') : z' + W.E p' < z + W.E p :=
  add_lt_add_of_le_of_lt (buys_antitone h h' hp) (hE hp0 (hp0.trans hp) hp)

/-- A larger quantity is absorbed only at a price that is not higher. -/
lemma price_le (hE : StrictAntiOn W.E (Ioi 0)) {p p' z z' : ℝ} (hp0 : 0 < p) (h : W.Buys p z)
    (h' : W.Buys p' z') (hx : z + W.E p ≤ z' + W.E p') : p' ≤ p := by
  by_contra hc
  exact absurd (demand_strict hE hp0 h h' (not_le.1 hc)) (not_lt.2 hx)

lemma surplus_eq {p z z' : ℝ} (h : W.Buys p z) (h' : W.Buys p z') : W.B z - p * z = W.B z' - p * z' :=
  le_antisymm (h'.2 z h.1) (h.2 z' h'.1)

lemma surplus_anti {p p' z z' : ℝ} (h : W.Buys p z) (h' : W.Buys p' z') (hp : p ≤ p') :
    W.B z' - p' * z' ≤ W.B z - p * z := by
  have := h.2 z' h'.1
  nlinarith [mul_le_mul_of_nonneg_right hp h'.1]

open Classical in
/-- The price at which exports `x` are absorbed. -/
noncomputable def price (W : World) (x : ℝ) : ℝ :=
  if h : ∃ p, ∃ z, 0 < p ∧ W.Buys p z ∧ z + W.E p = x then h.choose else 0

open Classical in
/-- Purchases of the sanctioning country when exports are `x`. -/
noncomputable def bought (W : World) (x : ℝ) : ℝ :=
  if h : ∃ z, W.Buys (W.price x) z ∧ z + W.E (W.price x) = x then h.choose else 0

section regular

variable {pf xf zf : ℝ} (h : W.Regular pf xf zf)
include h

lemma price_spec {x : ℝ} (hx : x ∈ Icc 0 xf) :
    0 < W.price x ∧ W.Buys (W.price x) (W.bought x) ∧ W.bought x + W.E (W.price x) = x := by
  have h1 := h.absorb x hx
  have h2 : ∃ z, 0 < W.price x ∧ W.Buys (W.price x) z ∧ z + W.E (W.price x) = x := by
    unfold price; rw [dite_eq_left h1]; exact h1.choose_spec
  have h3 : ∃ z, W.Buys (W.price x) z ∧ z + W.E (W.price x) = x := by
    obtain ⟨z, -, hz⟩ := h2; exact ⟨z, hz⟩
  have h4 : W.bought x = h3.choose := by unfold bought; rw [dite_eq_left h3]
  obtain ⟨z, hz, -⟩ := h2
  rw [h4]
  exact ⟨hz, h3.choose_spec⟩

lemma price_unique {p z x : ℝ} (hx : x ∈ Icc 0 xf) (hp : 0 < p) (hb : W.Buys p z) (hc : z + W.E p = x) :
    p = W.price x := by
  obtain ⟨a, b, c⟩ := price_spec h hx
  exact le_antisymm (price_le h.others a b hb (by rw [c, hc])) (price_le h.others hp hb b (by rw [c, hc]))

lemma xf_mem : xf ∈ Icc 0 xf := ⟨h.free.quantity.1, le_rfl⟩

lemma xf_cap : xf ≤ W.cap := h.free.quantity.2.trans (min_le_right _ _)

lemma price_free : W.price xf = pf :=
  (price_unique h (xf_mem h) h.free.price h.free.buys h.free.clear).symm

lemma price_anti : AntitoneOn W.price (Icc 0 xf) := by
  intro x hx x' hx' hxx
  obtain ⟨a, b, c⟩ := price_spec h hx
  obtain ⟨a', b', c'⟩ := price_spec h hx'
  exact price_le h.others a b b' (by rw [c, c']; exact hxx)

lemma price_ge {x : ℝ} (hx : x ∈ Icc 0 xf) : pf ≤ W.price x := by
  rw [← price_free h]; exact price_anti h hx (xf_mem h) hx.2

/-- The price is a continuous function of exports: a jump would leave a range of prices without demand. -/
lemma price_cont : ContinuousOn W.price (Icc 0 xf) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨a, b, c⟩ := price_spec h hx
  obtain ⟨z1, hz1⟩ := h.purchase (W.price x + ε / 2) (by linarith)
  have d1 := demand_strict h.others a b hz1 (by linarith)
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = max (W.price x - ε / 2) (W.price x / 2) := ⟨_, rfl⟩
  have p20 : 0 < p2 := by rw [hp2]; exact lt_max_of_lt_right (by linarith)
  have p2l : p2 < W.price x := by rw [hp2]; exact max_lt (by linarith) (by linarith)
  have p2g : W.price x - ε / 2 ≤ p2 := by rw [hp2]; exact le_max_left _ _
  obtain ⟨z2, hz2⟩ := h.purchase p2 p20
  have d2 := demand_strict h.others p20 hz2 b p2l
  rw [c] at d1 d2
  refine ⟨min (x - (z1 + W.E (W.price x + ε / 2))) (z2 + W.E p2 - x), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy hd
  obtain ⟨a', b', c'⟩ := price_spec h hy
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have m1 := min_le_left (x - (z1 + W.E (W.price x + ε / 2))) (z2 + W.E p2 - x)
  have m2 := min_le_right (x - (z1 + W.E (W.price x + ε / 2))) (z2 + W.E p2 - x)
  constructor
  · by_contra hc
    have := demand_strict h.others a' b' hz2 (by linarith)
    linarith
  · by_contra hc
    have := demand_strict h.others (by linarith) hz1 b' (by linarith : W.price x + ε / 2 < W.price y)
    linarith

/-- At the free price, producing more pays as long as the free quantity is not exceeded. -/
lemma profit_mono {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t ≤ xf) : W.C t - W.C x ≤ pf * (t - x) := by
  have hcap := xf_cap h
  have hc : ConcaveOn ℝ (Icc 0 W.cap) fun s => pf * s - W.C s :=
    ((LinearMap.mulLeft ℝ pf).concaveOn (convex_Icc 0 W.cap)).sub h.cost_convex
  have mx : x ∈ Icc 0 W.cap := ⟨hx, (hxt.trans ht).trans hcap⟩
  have mf : xf ∈ Icc 0 W.cap := ⟨(hx.trans hxt).trans ht, hcap⟩
  have h1 := hc.min_le_of_mem_Icc mx mf ⟨hxt, ht⟩
  have h2 := h.free.supply x (by rwa [min_self])
  rw [min_eq_left h2] at h1
  linarith

/-- **Exports under a limit.** In every market equilibrium with limit `q` exports are the smaller of the
limit and the free quantity; a limit above the free quantity does not bind. -/
theorem exports_eq {q p x z : ℝ} (he : W.Equil q p x z) : x = min q xf := by
  have hx := he.quantity
  have hxf0 := h.free.quantity.1
  have hcap := xf_cap h
  rcases lt_trichotomy x xf with hlt | rfl | hgt
  · rw [min_def]
    by_contra hne
    -- exports could be raised at a price above the free price
    have hp : pf < p := by
      rcases (price_le h.others he.price he.buys h.free.buys (by rw [he.clear, h.free.clear]; exact hlt.le)).eq_or_lt with e | e
      · have := h.free_unique z (by rw [e]; exact he.buys)
        have h1 := he.clear
        have h2 := h.free.clear
        rw [this, ← e] at h1
        linarith
      · exact e
    obtain ⟨t, ht⟩ : ∃ t, t = min q xf := ⟨_, rfl⟩
    have htx : x < t := by
      have h1 : x ≤ q := hx.2.trans (min_le_left _ _)
      rw [ht]
      refine lt_min (lt_of_le_of_ne h1 fun e => hne ?_) hlt
      rw [ite_eq_left (by rw [← e]; exact hlt.le)]; exact e
    have ht1 : t ≤ xf := by rw [ht]; exact min_le_right _ _
    have ht2 : t ∈ Icc 0 (min q W.cap) :=
      ⟨hx.1.trans htx.le, by rw [ht]; exact min_le_min_left _ hcap⟩
    have s1 := he.supply t ht2
    have s2 : W.C t - W.C x ≤ pf * (t - x) := profit_mono h hx.1 htx.le ht1
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 htx)]
  · rw [min_eq_right (hx.2.trans (min_le_left _ _))]
  · exfalso
    have hp : p < pf := by
      rcases (price_le h.others h.free.price h.free.buys he.buys (by rw [he.clear, h.free.clear]; exact hgt.le)).eq_or_lt with e | e
      · have := h.free_unique z (by rw [← e]; exact he.buys)
        have h1 := he.clear
        have h2 := h.free.clear
        rw [this, e] at h1
        linarith
      · exact e
    have s1 := he.supply xf ⟨hxf0, hgt.le.trans hx.2⟩
    have s2 := h.free.supply x ⟨hx.1, by rw [min_self]; exact hx.2.trans (min_le_right _ _)⟩
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hgt)]

/-- Every quantity up to the free one is the equilibrium under the limit equal to it. -/
lemma equil_at {x : ℝ} (hx : x ∈ Icc 0 xf) : W.Equil x (W.price x) x (W.bought x) := by
  obtain ⟨a, b, c⟩ := price_spec h hx
  have e : min x W.cap = x := min_eq_left (hx.2.trans (xf_cap h))
  refine ⟨a, ⟨hx.1, e.ge⟩, fun x' hx' => ?_, b, c⟩
  rw [e] at hx'
  have := profit_mono h hx'.1 hx'.2 hx.2
  nlinarith [mul_le_mul_of_nonneg_right (price_ge h hx) (sub_nonneg.2 hx'.2)]

/-- The reduced game behind the world economy. -/
noncomputable def game (W : World) (xf : ℝ) : Game where
  x0 := xf
  ρ := fun x => W.price x * x - W.C x
  S := fun x => W.B (W.bought x) - W.price x * W.bought x
  D := W.D
  G := W.G
  L := W.claims

lemma game_regular : (game W xf).Regular where
  debtor := h.debtor
  x0_nonneg := h.free.quantity.1
  ρ_cont := ((price_cont h).mul continuousOn_id).sub (h.cost_cont.mono (Icc_subset_Icc_right (xf_cap h)))
  ρ_nonneg := by
    intro x hx
    have := (equil_at h hx).supply 0 ⟨le_rfl, le_min hx.1 (hx.1.trans (hx.2.trans (xf_cap h)))⟩
    rw [h.cost_zero] at this
    show 0 ≤ W.price x * x - W.C x
    linarith
  S_mono := by
    intro x hx x' hx' hxx
    exact surplus_anti (price_spec h hx').2.1 (price_spec h hx).2.1 (price_anti h hx hx' hxx)
  G_mono := h.damage
  L_nonneg := mul_nonneg h.α_nonneg h.debt_nonneg

/-- **The reduction.** A play of the world economy is a point of the reduced game with the same payoff. -/
lemma play_reduce {q p x z : ℝ} {r : Bool} (hp : W.Play q p x z r) :
    (game W xf).Adm x r ∧ ∀ η, W.welfare η p x z r = (game W xf).pay η x r := by
  have e := exports_eq h hp.market
  have hx : x ∈ Icc 0 xf := ⟨hp.market.quantity.1, by rw [e]; exact min_le_right _ _⟩
  have ep := price_unique h hx hp.market.price hp.market.buys hp.market.clear
  have hb := hp.market.buys
  have hd := hp.debt
  rw [ep] at hb hd
  refine ⟨⟨hx, hd⟩, fun η => ?_⟩
  have := surplus_eq hb (price_spec h hx).2.1
  unfold welfare Game.pay Game.claim Game.harm Game.res game
  rw [ep, this]

lemma play_of_adm {x : ℝ} {r : Bool} (ha : (game W xf).Adm x r) :
    W.Play x (W.price x) x (W.bought x) r :=
  ⟨ha.1.1, equil_at h ha.1, ha.2⟩

theorem out_iff (η : ℝ) (r : Bool) : W.Out η r ↔ (game W xf).Out η r := by
  constructor
  · rintro ⟨q, p, x, z, h1, h2⟩
    obtain ⟨a, b⟩ := play_reduce h h1
    refine ⟨x, a, fun x' r' ha => ?_⟩
    have p' := play_of_adm h ha
    rw [← b η, ← (play_reduce h p').2 η]
    exact h2 _ _ _ _ _ p'
  · rintro ⟨x, h1, h2⟩
    have p1 := play_of_adm h h1
    refine ⟨x, _, x, _, p1, fun q' p' x' z' r' hp => ?_⟩
    obtain ⟨a, b⟩ := play_reduce h hp
    rw [b η, (play_reduce h p1).2 η]
    exact h2 _ _ a

lemma only_iff (η : ℝ) (r : Bool) : W.Only η r ↔ (game W xf).Only η r := by
  unfold Only Game.Only
  rw [out_iff h, out_iff h]

end regular

end World

end QR01
