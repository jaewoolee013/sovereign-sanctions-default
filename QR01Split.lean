import QR01Primitive
import QR01Robust
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Q-R01, the exact condition in terms of primitives

Fix the debtor, the exporter's cost and capacity, the damage function and the total demand for the exporter's oil. What may vary is how
total demand is divided between the sanctioning country and the others, and which share of the debt the sanctioning country
holds. `guaranteed_iff`: a change from default to repayment is impossible for every such division if and only if default without sanctions
leaves no more for the war than any repayment that a limit can induce.
-/

open Set MeasureTheory

namespace QR01

namespace Game

/-- Outcomes depend only on the values of revenue and surplus between zero and the free quantity. -/
lemma only_congr {g g' : Game} (h0 : g'.x0 = g.x0) (hD : g'.D = g.D) (hG : g'.G = g.G) (hL : g'.L = g.L)
    (hρ : ∀ x ∈ Icc 0 g.x0, g'.ρ x = g.ρ x) (hS : ∀ x ∈ Icc 0 g.x0, g'.S x = g.S x) (η : ℝ) (r : Bool) :
    g'.Only η r ↔ g.Only η r := by
  have res : ∀ x ∈ Icc 0 g.x0, g'.res x = g.res x := fun x hx => by unfold Game.res; rw [hD, hρ x hx]
  have adm : ∀ x r, g'.Adm x r ↔ g.Adm x r := by
    intro x r
    unfold Adm
    rw [h0]
    exact and_congr_right fun hx => by rw [hD, res x hx]
  have pay : ∀ x r, x ∈ Icc 0 g.x0 → g'.pay η x r = g.pay η x r := by
    intro x r hx
    unfold Game.pay claim harm
    rw [hS x hx, hL, hG, hD, res x hx]
  have out : ∀ r, g'.Out η r ↔ g.Out η r := by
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
  unfold Only
  rw [out, out]

end Game

namespace World

variable {W W' : World} {pf xf zf zf' : ℝ}

/-- Purchases of the sanctioning country are unique at every price between the free price `pf` and the price without exports. -/
def SingleDemand (W : World) (pf : ℝ) : Prop := ∀ p z z', p ∈ Icc pf (W.price 0) → W.Buys p z → W.Buys p z' → z = z'

/-- `W'` differs from `W` only in how total demand is divided between the sanctioning country and the others and in the
share of the debt that the sanctioning country holds. Total demand is the same at every price that a limit can bring about. -/
structure Division (W W' : World) (pf : ℝ) : Prop where
  cost : W'.C = W.C
  cap : W'.cap = W.cap
  debtor : W'.D = W.D
  damage : W'.G = W.G
  discount : W'.βh = W.βh
  share : W'.α ≤ 1
  demand : ∀ p z z', p ∈ Icc pf (W.price 0) → W.Buys p z → W'.Buys p z' → z' + W'.E p = z + W.E p

lemma price_range (h : W.Regular pf xf zf) {x : ℝ} (hx : x ∈ Icc 0 xf) : W.price x ∈ Icc pf (W.price 0) :=
  ⟨price_ge h hx, price_anti h ⟨le_rfl, h.free.quantity.1⟩ hx hx.1⟩

lemma price_eq (h : W.Regular pf xf zf) (h' : W'.Regular pf xf zf') (hd : Division W W' pf) {x : ℝ} (hx : x ∈ Icc 0 xf) :
    W'.price x = W.price x := by
  obtain ⟨a, b, c⟩ := price_spec h hx
  obtain ⟨z, hz⟩ := h'.purchase _ a
  exact (price_unique h' hx a hz (by rw [hd.demand _ _ _ (price_range h hx) b hz, c])).symm

open Classical in
/-- Total demand for the exporter's oil at the price `p`. -/
noncomputable def total (W : World) (p : ℝ) : ℝ := (if h : ∃ z, W.Buys p z then h.choose else 0) + W.E p

lemma total_eq (hu : W.SingleDemand pf) {p z : ℝ} (hp : p ∈ Icc pf (W.price 0)) (hz : W.Buys p z) : W.total p = z + W.E p := by
  have h : ∃ z, W.Buys p z := ⟨z, hz⟩
  unfold total
  rw [dite_eq_left h, hu p _ _ hp h.choose_spec hz]

lemma total_strict (h : W.Regular pf xf zf) : StrictAntiOn W.total (Ioi 0) := by
  intro p hp p' hp' hpp
  have e := h.purchase p hp
  have e' := h.purchase p' hp'
  unfold total
  rw [dite_eq_left e, dite_eq_left e']
  exact demand_strict h.others hp e.choose_spec e'.choose_spec hpp

lemma total_price (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {x : ℝ} (hx : x ∈ Icc 0 xf) : W.total (W.price x) = x := by
  obtain ⟨-, b, c⟩ := price_spec h hx
  rw [total_eq hu (price_range h hx) b, c]

/-- The quantity between `s` and `xf` at which marginal value `price` equals `p`. -/
noncomputable def at_ (W : World) (s xf p : ℝ) : ℝ := max s (min (W.total p) xf)

lemma le_price (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {x p : ℝ} (hx : x ∈ Icc 0 xf) (hp : 0 < p) (hle : x ≤ W.total p) :
    p ≤ W.price x := by
  by_contra hc
  have : W.total p < W.total (W.price x) := total_strict h (price_spec h hx).1 hp (not_le.1 hc)
  rw [total_price h hu hx] at this
  linarith

lemma price_lt (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {x p : ℝ} (hx : x ∈ Icc 0 xf) (hp : 0 < p) (hlt : W.total p < x) :
    W.price x < p := by
  by_contra hc
  have : W.total (W.price x) ≤ W.total p := (total_strict h).antitoneOn hp (price_spec h hx).1 (not_lt.1 hc)
  rw [total_price h hu hx] at this
  linarith

lemma lt_price (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {x p : ℝ} (hx : x ∈ Icc 0 xf) (hp : 0 < p) (hlt : x < W.total p) :
    p < W.price x := by
  refine lt_of_le_of_ne (le_price h hu hx hp hlt.le) fun e => ?_
  have := total_price h hu hx
  rw [← e] at this
  linarith

/-- The area under the price curve net of the bill is largest where the price curve meets `p`. -/
lemma area (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s p : ℝ} (hs0 : 0 ≤ s) (hsx : s < xf) (hp : 0 < p) {y : ℝ} (hy : y ∈ Icc s xf)
    (hne : y ≠ W.at_ s xf p) :
    (∫ t in s..y, W.price t) - p * (y - s) < (∫ t in s..(W.at_ s xf p), W.price t) - p * (W.at_ s xf p - s) := by
  obtain ⟨X, hX⟩ : ∃ X, X = W.at_ s xf p := ⟨_, rfl⟩
  rw [← hX] at hne ⊢
  have hX' : X = max s (min (W.total p) xf) := hX
  have hXs : s ≤ X := by rw [hX']; exact le_max_left _ _
  have hXx : X ≤ xf := by rw [hX']; exact max_le hsx.le (min_le_right _ _)
  have hc : ContinuousOn W.price (Icc 0 xf) := price_cont h
  have int : ∀ {a b}, s ≤ a → a ≤ b → b ≤ xf → IntervalIntegrable W.price volume a b := fun {a b} h1 h2 h3 =>
    (hc.mono (Icc_subset_Icc (hs0.trans h1) h3)).intervalIntegrable_of_Icc h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have e := intervalIntegral.integral_add_adjacent_intervals (int le_rfl hy.1 hy.2) (int hy.1 hlt.le hXx)
    have hXt : X ≤ W.total p := by
      rcases max_choice s (min (W.total p) xf) with e' | e' <;> rw [e'] at hX'
      · linarith [hy.1]
      · rw [hX']; exact min_le_left _ _
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => p) (g := W.price) hlt continuousOn_const
      (hc.mono (Icc_subset_Icc (hs0.trans hy.1) hXx))
      (fun t ht => le_price h hu ⟨(hs0.trans hy.1).trans ht.1.le, ht.2.trans hXx⟩ hp (ht.2.trans hXt))
      ⟨y, ⟨le_rfl, hlt.le⟩, lt_price h hu ⟨hs0.trans hy.1, hy.2⟩ hp (hlt.trans_le hXt)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have e := intervalIntegral.integral_add_adjacent_intervals (int le_rfl hXs hXx) (int hXs hlt.le hy.2)
    have big : ∀ t, X < t → t ≤ xf → W.total p < t := by
      intro t h1 h2
      have : min (W.total p) xf < t := (by rw [hX']; exact le_max_right _ _ : min (W.total p) xf ≤ X).trans_lt h1
      rcases min_lt_iff.1 this with h' | h'
      · exact h'
      · linarith
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := W.price) (g := fun _ => p) hlt
      (hc.mono (Icc_subset_Icc (hs0.trans hXs) hy.2)) continuousOn_const
      (fun t ht => (price_lt h hu ⟨(hs0.trans hXs).trans ht.1.le, ht.2.trans hy.2⟩ hp (big t ht.1 (ht.2.trans hy.2))).le)
      ⟨y, ⟨hlt.le, le_rfl⟩, price_lt h hu ⟨hs0.trans hy.1, hy.2⟩ hp (big y hlt hy.2)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- The division of total demand in which the sanctioning country buys the share `ε` of every unit sold between `s` and `xf` and
nothing else, and holds the share `a` of the debt. -/
noncomputable def divide (W : World) (s xf ε a : ℝ) : World where
  B := fun z => ε * ∫ t in s..(min (s + z / ε) xf), W.price t
  E := fun p => W.total p - ε * (W.at_ s xf p - s)
  C := W.C
  cap := W.cap
  D := W.D
  G := W.G
  α := a
  βh := W.βh

lemma divide_buys (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s ε a p : ℝ} (hs0 : 0 ≤ s) (hsx : s < xf) (hε : 0 < ε) (hp : 0 < p) (z : ℝ) :
    (W.divide s xf ε a).Buys p z ↔ z = ε * (W.at_ s xf p - s) := by
  obtain ⟨X, hX⟩ : ∃ X, X = W.at_ s xf p := ⟨_, rfl⟩
  have hX' : X = max s (min (W.total p) xf) := hX
  have hXs : s ≤ X := by rw [hX']; exact le_max_left _ _
  have hXx : X ≤ xf := by rw [hX']; exact max_le hsx.le (min_le_right _ _)
  have val : ∀ z, 0 ≤ z → z ≠ ε * (X - s) →
      ε * (∫ t in s..(min (s + z / ε) xf), W.price t) - p * z <
        ε * (∫ t in s..(min (s + ε * (X - s) / ε) xf), W.price t) - p * (ε * (X - s)) := by
    intro z hz hne
    obtain ⟨y, hy⟩ : ∃ y, y = s + z / ε := ⟨_, rfl⟩
    have ez : z = ε * (y - s) := by rw [hy]; field_simp; ring
    have hys : s ≤ y := by rw [hy]; have : 0 ≤ z / ε := by positivity
                           linarith
    rw [← hy, show s + ε * (X - s) / ε = X by field_simp; ring, min_eq_left hXx]
    have hyX : y ≠ X := fun e => hne (by rw [ez, e])
    have main : (∫ t in s..(min y xf), W.price t) - p * (y - s) < (∫ t in s..X, W.price t) - p * (X - s) := by
      by_cases hm : min y xf = X
      · rw [hm]
        have : X < y := lt_of_le_of_ne (by rw [← hm]; exact min_le_left _ _) (Ne.symm hyX)
        nlinarith
      · have h1 := area h hu hs0 hsx hp (y := min y xf) ⟨le_min hys hsx.le, min_le_right _ _⟩ (by rwa [← hX])
        rw [← hX] at h1
        have h2 : min y xf ≤ y := min_le_left _ _
        nlinarith
    rw [ez]
    nlinarith [mul_lt_mul_of_pos_left main hε]
  rw [← hX]
  constructor
  · rintro ⟨hz, H⟩
    by_contra hne
    have := H (ε * (X - s)) (mul_nonneg hε.le (sub_nonneg.2 hXs))
    exact absurd (val z hz hne) (not_lt.2 this)
  · rintro rfl
    refine ⟨mul_nonneg hε.le (sub_nonneg.2 hXs), fun z' hz' => ?_⟩
    by_cases e : z' = ε * (X - s)
    · rw [e]
    · exact (val z' hz' e).le

lemma at_price (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s x : ℝ} (hx : x ∈ Icc 0 xf) : W.at_ s xf (W.price x) = max s x := by
  unfold at_; rw [total_price h hu hx, min_eq_left hx.2]

lemma divide_regular (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s ε a : ℝ} (hs0 : 0 ≤ s) (hsx : s < xf) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (ha : 0 ≤ a) : (W.divide s xf ε a).Regular pf xf (ε * (xf - s)) := by
  have hxf := xf_mem h
  have ap : W.at_ s xf pf = xf := by
    have := at_price h hu (s := s) hxf
    rw [price_free h] at this; rw [this, max_eq_right hsx.le]
  have tp : W.total pf = xf := by
    have := total_price h hu hxf
    rwa [price_free h] at this
  refine ⟨h.debtor, h.cost_convex, h.cost_cont, h.cost_zero, ?_, ⟨h.free.price, h.free.quantity, h.free.supply, ?_, ?_⟩, ?_, ?_, ?_, h.damage, ha,
    h.debt_nonneg⟩
  · intro p hp p' hp' hpp
    have ht := total_strict h hp hp' hpp
    show W.total p' - ε * (W.at_ s xf p' - s) < W.total p - ε * (W.at_ s xf p - s)
    have hl : W.at_ s xf p - W.at_ s xf p' ≤ W.total p - W.total p' := by
      unfold at_
      have h1 : min (W.total p) xf ≤ min (W.total p') xf + (W.total p - W.total p') := by
        rcases min_choice (W.total p') xf with e | e <;> rw [e]
        · linarith [min_le_left (W.total p) xf]
        · linarith [min_le_right (W.total p) xf]
      have h2 : max s (min (W.total p) xf) ≤ max s (min (W.total p') xf) + (W.total p - W.total p') :=
        max_le (by linarith [le_max_left s (min (W.total p') xf)]) (by linarith [le_max_right s (min (W.total p') xf)])
      linarith
    nlinarith
  · refine (divide_buys h hu hs0 hsx hε h.free.price _).2 ?_
    rw [ap]
  · show ε * (xf - s) + (W.total pf - ε * (W.at_ s xf pf - s)) = xf
    rw [ap, tp]; ring
  · intro z hz
    have := (divide_buys h hu hs0 hsx hε h.free.price z).1 hz
    rwa [ap] at this
  · exact fun p hp => ⟨_, (divide_buys h hu hs0 hsx hε hp _).2 rfl⟩
  · intro x hx
    have hp := (price_spec h hx).1
    refine ⟨W.price x, _, hp, (divide_buys h hu hs0 hsx hε hp _).2 rfl, ?_⟩
    show ε * (W.at_ s xf (W.price x) - s) + (W.total (W.price x) - ε * (W.at_ s xf (W.price x) - s)) = x
    rw [total_price h hu hx]; ring

lemma divide_division (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s ε a : ℝ} (hs0 : 0 ≤ s) (hsx : s < xf) (hε : 0 < ε) (ha : a ≤ 1) :
    Division W (W.divide s xf ε a) pf := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ha, fun p z z' hp hz hz' => ?_⟩
  rw [(divide_buys h hu hs0 hsx hε (h.free.price.trans_le hp.1) z').1 hz']
  show ε * (W.at_ s xf p - s) + (W.total p - ε * (W.at_ s xf p - s)) = z + W.E p
  rw [total_eq hu hp hz]; ring

/-- The oil surplus after the division: zero up to `s` and positive at the free quantity. -/
lemma divide_surplus (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) {s ε a : ℝ} (hs0 : 0 ≤ s) (hsx : s < xf) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ y ∈ Icc 0 s, (game (W.divide s xf ε a) xf).S y = 0) ∧
      (game (W.divide s xf ε a) xf).S xf = ε * ((∫ t in s..xf, W.price t) - pf * (xf - s)) := by
  have h' := divide_regular h hu hs0 hsx hε hε1 ha
  have hd := divide_division h hu hs0 hsx hε ha1
  have val : ∀ x ∈ Icc 0 xf, (game (W.divide s xf ε a) xf).S x =
      ε * (∫ t in s..(max s x), W.price t) - W.price x * (ε * (max s x - s)) := by
    intro x hx
    have hp := (price_spec h hx).1
    have e := price_eq h h' hd hx
    have b := (price_spec h' hx).2.1
    rw [e] at b
    have b' := (divide_buys h hu hs0 hsx hε hp _).1 b
    rw [at_price h hu hx] at b'
    show ε * (∫ t in s..(min (s + (W.divide s xf ε a).bought x / ε) xf), W.price t) -
      (W.divide s xf ε a).price x * (W.divide s xf ε a).bought x = _
    rw [e, b', show s + ε * (max s x - s) / ε = max s x by field_simp; ring, min_eq_left (max_le hsx.le hx.2)]
  constructor
  · intro y hy
    rw [val y ⟨hy.1, hy.2.trans hsx.le⟩, max_eq_left hy.2, intervalIntegral.integral_same]; ring
  · rw [val xf (xf_mem h), max_eq_right hsx.le, price_free h]; ring

/-- **Exact condition in terms of primitives.** Fix the debtor, cost, capacity, damage and total demand, with default strictly preferred
without sanctions. For no division of total demand between the sanctioning country and the others and no share in the
debt does the outcome change from default to repayment, if and only if default without sanctions leaves no more for the war than any
repayment that some limit induces. -/
theorem guaranteed_iff (h : W.Regular pf xf zf) (hu : W.SingleDemand pf) (hGs : StrictMono W.G) (hGc : Continuous W.G)
    (hB : 0 < W.D.κ + W.βh * W.D.B) (h0 : ¬ W.Free pf xf true) :
    (∀ W' zf', W'.Regular pf xf zf' → Division W W' pf → ¬ Changes W'.Only 1 false) ↔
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
    obtain ⟨s, L, hs0, hsx, hL0, hL1, hR⟩ := Game.reversal_of reg hGc h0' hy hlt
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
    refine H _ _ h' hd ((changes_iff h' 1 false).2 ?_)
    refine (show ∀ {O O' : ℝ → Bool → Prop}, (∀ η r, O' η r ↔ O η r) → Changes O 1 false → Changes O' 1 false from
      fun {O O'} e ⟨η, k1, k2, k3⟩ => ⟨η, k1, k2, fun i hi => (e _ _).2 (k3 i hi)⟩) (fun η r => ?_) hch
    refine Game.only_congr (g := (game W xf).withSurplus (game (W.divide s xf ε a) xf).S (ε * θ * L)) (g' := game (W.divide s xf ε a) xf) rfl rfl rfl ?_ (fun x hx => ?_) (fun x _ => rfl) η r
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
    rw [changes_iff h']
    refine (Game.changes_of_no_return fun η₁ η₂ h1 h12 o1 o2 => Game.no_reversal reg' hfree (fun y hy => ?_) h1 h12 o1 o2).1
    have := H y ⟨hy.1, (eb y hy.1 true).1 hy.2⟩
    show W'.D.war false (W'.D.y0 + (W'.price xf * xf - W'.C xf)) ≤ W'.D.war true (W'.D.y0 + (W'.price y * y - W'.C y))
    rw [hd.debtor, hd.cost, price_eq h h' hd hy.1, price_free h']
    exact this

end World

end QR01
