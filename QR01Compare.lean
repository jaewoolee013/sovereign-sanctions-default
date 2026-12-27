import QR01Main

/-!
# Q-R01, comparisons in the examples: the price response, the creditor share, the tie rule
-/

open Set

namespace QR01

namespace Lin

/-- **The price response alone creates the reversal.** The economy of `pattern_DRD` with the oil price held at
its value without sanctions: the debtor defaults under every limit. All other primitives are the same. -/
theorem frozen_front (x : ℝ) : ¬ (World.frozen (front (1 / 11)).world 1 3 1).Adm x true := by
  have ok := front_ok (α := 1 / 11) (by norm_num)
  have reg := world_regular ok
  rw [show (front (1 / 11)).A - (front (1 / 11)).cap = 1 by norm_num [front]] at reg
  refine World.frozen_never reg (by norm_num [front, world, debtor]) (fun hf => ?_) x
  have h2 : (front (1 / 11)).world.Free ((front (1 / 11)).A - (front (1 / 11)).cap) (front (1 / 11)).cap true := by
    rw [show (front (1 / 11)).A - (front (1 / 11)).cap = 1 by norm_num [front]]; exact hf
  have := (free_iff_lin ok true).1 h2
  norm_num [front] at this

/-- The economy with three changes, with the oil price held at its value without sanctions: at most one change,
from repayment to default. -/
theorem frozen_back3 : ¬ Changes (World.frozen back3.world 6 6 1).Only 1 false ∧ ¬ Changes (World.frozen back3.world 6 6 1).Only 2 true := by
  have reg := world_regular back3_ok
  rw [show back3.A - back3.cap = 6 by norm_num [back3]] at reg
  exact World.frozen_once reg

/-- **The tie rule matters when default costs more at date 0.** In the economy of `pattern_RDR`, if an indifferent
debtor repays, no optimal sanction leads to default at any weight. -/
theorem back_tie_never_default {η : ℝ} (hη : 0 ≤ η) (q p x z : ℝ) : ¬ back.world.OptT η q p x z false := by
  have ok := back_ok
  have reg := world_regular ok
  intro ho
  have hT := World.optT_reduce reg ho
  refine Game.tie_no_default (World.game_regular reg) ?_ ?_ ((World.free_iff reg true).2 ((free_iff_lin ok true).2 ?_)) hη x hT
  · -- the surplus is `x + 1`
    have e : ∀ x ∈ Icc 0 back.cap, (World.game back.world back.cap).S x = x + 1 := by
      intro x hx
      obtain ⟨a, b, c⟩ := World.price_spec reg hx
      have hx3 : x ≤ 3 := hx.2
      have hx0 : 0 ≤ x := hx.1
      have hu : World.price back.world x = 4 - x := by
        refine (World.price_unique reg hx (p := 4 - x) (z := 1) (by linarith) ?_ ?_).symm
        · refine (buys_iff ok (by linarith) ?_ 1).2 rfl
          show 4 - x ≤ 4; linarith
        · show (1:ℝ) + (4 - (4 - x) - 1) = x; ring
      have hz : World.bought back.world x = 1 := by
        rw [hu] at b
        refine (buys_iff ok (by linarith) ?_ _).1 b
        show 4 - x ≤ 4; linarith
      show (4 + 1) * min (World.bought back.world x) 1 - World.price back.world x * World.bought back.world x = x + 1
      rw [hz, hu, min_self]; ring
    intro x hx y hy hxy
    rw [e x hx, e y hy]; linarith
  · show back.φ0 + back.Δ < back.φ0; norm_num [back]
  · norm_num [back]

/-- In the same economy and with the same rule there is **no optimal sanction at all** for `3/5 < η < 9/7`: every limit
that induces default can be improved by a slightly different one. -/
theorem back_tie_no_optimum {η : ℝ} (h0 : 3 / 5 < η) (h1 : η < 9 / 7) (q p x z : ℝ) (r : Bool) : ¬ back.world.OptT η q p x z r := by
  have ok := back_ok
  have hη : 0 ≤ η := by linarith
  cases r
  · exact back_tie_never_default hη q p x z
  · rintro ⟨⟨hp, -⟩, hb⟩
    obtain ⟨-, hx, hw⟩ := play_iff ok hp
    -- the value of default at the tie `5/2` is higher than that of any play with repayment
    have hlt : back.world.welfare η p x z true < linPay back η (5 / 2) false := by
      obtain ⟨⟨q1, p1, x1, z1, o1⟩, hno⟩ := pattern_RDR.2.2.1 η h0 h1
      obtain ⟨-, -, hw1⟩ := play_iff ok o1.1
      obtain ⟨q2, p2, z2, hp2⟩ := reach ok (x := 5 / 2) (r := false) ⟨by norm_num, by norm_num [back]⟩ (by norm_num [back])
      obtain ⟨-, -, hw2⟩ := play_iff ok hp2
      by_contra hc
      -- repayment at `x` would then be at least as good as default at `5/2`, the best default play
      have best : ∀ q' p' x' z' r', back.world.Play q' p' x' z' r' →
          back.world.welfare η p' x' z' r' ≤ back.world.welfare η p x z true := by
        intro q' p' x' z' r' h'
        cases r'
        · obtain ⟨hx', hd', hw'⟩ := play_iff ok h'
          rw [hw' η]
          refine le_trans ?_ (not_lt.1 hc)
          obtain ⟨a, b⟩ := hx'
          change x' ≤ 3 at b
          simp only [linPay, back, Bool.false_eq_true, ite_false] at hd' ⊢
          have : x' ≤ 5 / 2 := by nlinarith
          have : 3 / 2 ≤ x' := by nlinarith
          nlinarith
        · refine hb _ _ _ _ _ ⟨h', fun h => absurd h (by decide)⟩
      exact hno ⟨q, p, x, z, hp, best⟩
    -- by continuity it is higher already at a quantity slightly below `5/2`, where default is strictly preferred
    have hc : ContinuousAt (fun y => linPay back η y false) (5 / 2) := by
      unfold linPay
      fun_prop
    have ev := hc.eventually (lt_mem_nhds hlt)
    have ev1 := ev.filter_mono (nhdsWithin_le_nhds (s := Iio (5 / 2)))
    have ev2 : ∀ᶠ y in nhdsWithin (5 / 2 : ℝ) (Iio (5 / 2)), y ∈ Ioo (3 / 2) (5 / 2) := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨y, hy, hyI⟩ := (ev1.and ev2).exists
    have hyI1 := hyI.1
    have hyI2 := hyI.2
    have hq : 0 < (y - 3 / 2) * (5 / 2 - y) := mul_pos (by linarith) (by linarith)
    obtain ⟨q', p', z', hp'⟩ := reach ok (x := y) (r := false) ⟨by linarith, by show y ≤ 3; linarith⟩ (by
      simp only [back, Bool.false_eq_true, ite_false]; nlinarith)
    obtain ⟨-, -, hw'⟩ := play_iff ok hp'
    have hp0 := hp'.market.price
    have hrev : p' * y - back.world.C y = y * (4 - y) := by
      have reg := world_regular ok
      have hyc : y ∈ Icc 0 back.cap := ⟨by linarith, by show y ≤ 3; linarith⟩
      have e1 := World.price_unique reg hyc hp0 hp'.market.buys hp'.market.clear
      have e2 := World.price_unique reg hyc (p := 4 - y) (z := 1) (by linarith)
        ((buys_iff ok (by linarith) (by show 4 - y ≤ 4; linarith) 1).2 rfl) (by show (1:ℝ) + (4 - (4 - y) - 1) = y; ring)
      rw [e1, ← e2]
      show (4 - y) * y - 0 = _; ring
    have := hb q' p' y z' false ⟨hp', fun _ ht => ?_⟩
    · rw [hw' η] at this; linarith
    · rw [hrev] at ht
      have := (best_iff ok (v := y * (4 - y)) (by nlinarith) true).1 ht
      simp only [back, ite_true] at this
      nlinarith

end Lin

end QR01
