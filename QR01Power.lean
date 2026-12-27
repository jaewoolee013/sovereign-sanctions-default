import QR01Bent
import QR01Rising

/-!
# Q-R01, an exporter that sees its influence on the price

The model has a price-taking exporter. If net revenue rises with the quantity up to the free quantity, an exporter that takes the price effect into account would
choose the same quantity under every limit, so nothing changes. This holds in all examples of the case in which default costs more now. In the other case the
gain from a limit comes from price taking, see `Game.no_revenue_gain`.
-/

open Set

namespace QR01

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- Under any limit, exports of the price-taking exporter also maximise net revenue at the market price that each quantity brings about. -/
theorem price_maker (h : W.Regular pf xf zf) (hm : MonotoneOn (game W xf).ρ (Icc 0 xf)) {q p x z : ℝ} {r : Bool} (H : W.Play q p x z r) :
    ∀ x' ∈ Icc 0 (min q xf), W.price x' * x' - W.C x' ≤ p * x - W.C x := by
  intro x' hx'
  have e : x = min q xf := exports_eq h H.market
  have hx : x ∈ Icc 0 xf := by rw [e]; exact ⟨le_min H.limit h.free.quantity.1, min_le_right _ _⟩
  have hp : p = W.price x := price_unique h hx H.market.price H.market.buys H.market.clear
  have := hm ⟨hx'.1, hx'.2.trans (min_le_right _ _)⟩ hx (by rw [e]; exact hx'.2)
  rw [hp]; exact this

end World

lemma lin_revenue {l : Lin} (h : l.Ok) {x : ℝ} (hx : x ∈ Icc 0 l.cap) : (World.game l.world l.cap).ρ x = (l.A - x) * x := by
  have hp0 : 0 < l.A - x := by linarith [hx.2, h.capA]
  have : l.world.price x = l.A - x := (World.price_unique (Lin.world_regular h) hx hp0 ((Lin.buys_iff h hp0 (by linarith [hx.1]) 1).2 rfl)
    (by show 1 + (l.A - (l.A - x) - 1) = x; ring)).symm
  show l.world.price x * x - 0 = _
  rw [this]; ring

lemma lin_surplus {l : Lin} (h : l.Ok) {x : ℝ} (hx : x ∈ Icc 0 l.cap) : (World.game l.world l.cap).S x = 1 + x := by
  have hp0 : 0 < l.A - x := by linarith [hx.2, h.capA]
  have e : l.world.price x = l.A - x := (World.price_unique (Lin.world_regular h) hx hp0 ((Lin.buys_iff h hp0 (by linarith [hx.1]) 1).2 rfl)
    (by show 1 + (l.A - (l.A - x) - 1) = x; ring)).symm
  have hb := (World.price_spec (Lin.world_regular h) hx).2.1
  rw [e] at hb
  have ez := (Lin.buys_iff h hp0 (by linarith [hx.1]) _).1 hb
  show (l.A + 1) * min (l.world.bought x) 1 - l.world.price x * l.world.bought x = _
  rw [ez, e, min_self]; ring

/-- With linear demand and capacity at most half the choke quantity the surplus per unit of revenue rises. -/
theorem lin_rising {l : Lin} (h : l.Ok) (hc : 2 * l.cap ≤ l.A) : (World.game l.world l.cap).Rising where
  ρ_mono := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 l.cap := hx
    have hy' : y ∈ Icc 0 l.cap := hy
    rw [lin_revenue h hx', lin_revenue h hy']
    nlinarith [mul_pos (sub_pos.2 hxy) (show 0 < l.A - x - y by linarith [hx'.2, hy'.2])]
  slope := by
    intro a ha b hb c hc' d hd hab hcd hac hbd
    rw [lin_revenue h ha, lin_revenue h hb, lin_revenue h hc', lin_revenue h hd, lin_surplus h ha, lin_surplus h hb, lin_surplus h hc', lin_surplus h hd]
    have := mul_nonneg (mul_nonneg (sub_pos.2 hab).le (sub_pos.2 hcd).le) (show 0 ≤ (c + d) - (a + b) by linarith)
    linear_combination this

/-- Net revenue rises up to the free quantity in the economies with linear demand `12 - p` and capacity 6, and in the convex-demand market. -/
theorem revenue_rises :
    (∀ l : Lin, l.Ok → 2 * l.cap ≤ l.A → MonotoneOn (World.game l.world l.cap).ρ (Icc 0 l.cap)) ∧
      ∀ l : Bent, l.Ok → MonotoneOn (World.game l.world 1).ρ (Icc 0 1) := by
  exact ⟨fun l h hc => (lin_rising h hc).ρ_mono.monotoneOn, fun l h => (Bent.is_falling h).ρ_mono.monotoneOn⟩

end QR01
