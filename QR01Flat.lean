import QR01Power

/-!
# Q-R01, two missing examples

1. A market in which the surplus per unit of the exporter's revenue is constant: total demand `4 / p - 1`. The bound of two changes in `World.one_direction` is attained
by both patterns.
2. The change from repayment to default occurs when free revenue is at most `φ0 - κ`, so the bound of one change in that case is attained.
-/

open Set

namespace QR01

namespace Bent

variable (l : Bent)

/-- The debtor of `Bent` in the market with total demand `4 / p - 1` and capacity 3. The price at exports `x` is `4 / (1 + x)`. -/
noncomputable def flat : World where
  B := fun z => (4 + 1) * min z 1
  E := fun p => 4 / p - 1 - 1
  C := fun _ => 0
  cap := 3
  D := l.lin.debtor
  G := fun w => w
  α := l.α
  βh := 1 / 2

variable {l}

lemma flat_buys (h : l.Ok) {p : ℝ} (h0 : 0 < p) (hp : p ≤ 4) (z : ℝ) : l.flat.Buys p z ↔ z = 1 :=
  Lin.buys_iff (lin_ok h) h0 (show p ≤ l.lin.A from hp) z

lemma flat_regular (h : l.Ok) : l.flat.Regular 1 3 1 := by
  have ok := lin_ok h
  refine ⟨Lin.debtor_regular ok, convexOn_const 0 (convex_Icc _ _), continuousOn_const, rfl, ?_, ?_, ?_, ?_, ?_, monotone_id, h.α0.le, ?_⟩
  · intro p hp p' _ hpp
    show 4 / p' - 1 - 1 < 4 / p - 1 - 1
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 4) (mem_Ioi.1 hp) hpp
    linarith
  · refine ⟨one_pos, ⟨by norm_num, (le_min le_rfl le_rfl)⟩, fun x' hx' => ?_, (flat_buys h (by norm_num) (by norm_num) 1).2 rfl, ?_⟩
    · have := hx'.2.trans (min_le_left _ _)
      change x' ≤ 3 at this
      show (1:ℝ) * x' - 0 ≤ 1 * 3 - 0
      linarith
    · show (1:ℝ) + (4 / 1 - 1 - 1) = 3; norm_num
  · intro z hz; exact (flat_buys h (by norm_num) (by norm_num) z).1 hz
  · intro p hp
    exact (Lin.world_regular ok).purchase p hp
  · intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    refine ⟨4 / (1 + x), 1, by positivity, (flat_buys h (by positivity) ?_ 1).2 rfl, ?_⟩
    · rw [div_le_iff₀ h1]; linarith [hx.1]
    · show (1:ℝ) + (4 / (4 / (1 + x)) - 1 - 1) = x
      field_simp; ring
  · show 0 ≤ l.φ0 + -l.Δ + 1 / 2 * (3 / 2)
    linarith [h.owed]

lemma flat_price (h : l.Ok) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : l.flat.price x = 4 / (1 + x) := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  refine (World.price_unique (flat_regular h) (x := x) (p := 4 / (1 + x)) (z := 1) hx (by positivity)
    ((flat_buys h (by positivity) (by rw [div_le_iff₀ h1]; linarith [hx.1]) 1).2 rfl) ?_).symm
  show (1:ℝ) + (4 / (4 / (1 + x)) - 1 - 1) = x
  field_simp; ring

/-- Net revenue at exports `x`. -/
noncomputable def rv (x : ℝ) : ℝ := 4 * x / (1 + x)

lemma rv_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : rv x ∈ Icc (0:ℝ) 3 := by
  obtain ⟨a, b⟩ := hx
  have h1 : 0 < 1 + x := by linarith
  unfold rv
  exact ⟨by positivity, by rw [div_le_iff₀ h1]; linarith⟩

lemma flat_revenue (h : l.Ok) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : (World.game l.flat 3).ρ x = rv x := by
  show l.flat.price x * x - 0 = _
  rw [flat_price h hx]; unfold rv; ring

lemma flat_surplus (h : l.Ok) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : (World.game l.flat 3).S x = 1 + rv x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  obtain ⟨a, b, -⟩ := World.price_spec (flat_regular h) hx
  rw [flat_price h hx] at a b
  have e := (flat_buys h a (by rw [div_le_iff₀ h1]; linarith [hx.1]) _).1 b
  show (4 + 1) * min (l.flat.bought x) 1 - l.flat.price x * l.flat.bought x = _
  rw [e, flat_price h hx, min_self]; unfold rv; field_simp; ring

/-- Each unit of the exporter's revenue brings one unit of surplus. -/
lemma flat_constant (h : l.Ok) : (World.game l.flat 3).Rising ∧ (World.game l.flat 3).Falling := by
  have m : StrictMonoOn (World.game l.flat 3).ρ (Icc 0 (World.game l.flat 3).x0) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc (0:ℝ) 3 := hx
    have hy' : y ∈ Icc (0:ℝ) 3 := hy
    rw [flat_revenue h hx', flat_revenue h hy']
    unfold rv
    rw [div_lt_div_iff₀ (by linarith [hx'.1]) (by linarith [hy'.1])]
    nlinarith
  refine ⟨⟨m, fun a ha b hb c hc d hd _ _ _ _ => le_of_eq ?_⟩, ⟨m, fun a ha b hb c hc d hd _ _ _ _ => le_of_eq ?_⟩⟩ <;>
    rw [flat_revenue h ha, flat_revenue h hb, flat_revenue h hc, flat_revenue h hd, flat_surplus h ha, flat_surplus h hb, flat_surplus h hc,
      flat_surplus h hd] <;> ring

/-- Payoff in terms of revenue `v`. -/
noncomputable def flatVal (l : Bent) (η v : ℝ) (r : Bool) : ℝ :=
  1 + v + (if r then l.α * (l.φ0 - l.Δ + 3 / 4) else 0) - η * (1 + v + if r then l.Δ else 0)

lemma flat_pay (h : l.Ok) {η x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (r : Bool) : (World.game l.flat 3).pay η x r = l.flatVal η (rv x) r := by
  unfold Game.pay Game.claim Game.harm Game.res Debtor.war flatVal
  rw [flat_surplus h hx, flat_revenue h hx]
  cases r
  · show 1 + rv x + 0 - η * (l.φ0 + 1 + rv x - l.φ0) = _
    simp only [Bool.false_eq_true, ite_false]; ring
  · show 1 + rv x + l.α * (l.φ0 + -l.Δ + 1 / 2 * (3 / 2)) - η * (l.φ0 + 1 + rv x - (l.φ0 + -l.Δ)) = _
    simp only [ite_true]; ring

lemma flat_adm (h : l.Ok) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (r : Bool) :
    (World.game l.flat 3).Adm x r ↔ if r then rv x ≤ l.rh else l.rh ≤ rv x := by
  have hb := Lin.best_iff (lin_ok h) (rv_mem hx).1 r
  have e : (World.game l.flat 3).res x = l.lin.debtor.y0 + rv x := by
    show l.lin.debtor.y0 + (World.game l.flat 3).ρ x = _
    rw [flat_revenue h hx]
  unfold Game.Adm
  rw [e, and_iff_right (show x ∈ Icc 0 (World.game l.flat 3).x0 from hx)]
  refine hb.trans ?_
  have hΔ := h.Δ0
  show (if r then 0 ≤ -l.Δ * (rv x - l.rh) else -l.Δ * (rv x - l.rh) ≤ 0) ↔ _
  cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> intro H
  · by_contra hn; nlinarith [mul_pos hΔ (sub_pos.2 (not_le.1 hn))]
  · nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 H)]
  · by_contra hn; nlinarith [mul_pos hΔ (sub_pos.2 (not_le.1 hn))]
  · nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 H)]

/-- One play that beats every play with the other outcome identifies the outcome. `w` is its revenue. -/
lemma flat_only (h : l.Ok) {η w : ℝ} (hη : 0 ≤ η) (hw : w ∈ Icc (0:ℝ) 3) {r : Bool} (hr : if r then w ≤ l.rh else l.rh ≤ w)
    (H : ∀ v ∈ Icc (0:ℝ) 3, (if !r then v ≤ l.rh else l.rh ≤ v) → l.flatVal η v (!r) < l.flatVal η w r) : l.flat.Only η r := by
  have reg := flat_regular h
  obtain ⟨s, hs, es⟩ : ∃ s ∈ Icc (0:ℝ) 3, rv s = w := by
    have h4 : 0 < 4 - w := by linarith [hw.2]
    refine ⟨w / (4 - w), ⟨div_nonneg hw.1 h4.le, by rw [div_le_iff₀ h4]; linarith [hw.2]⟩, ?_⟩
    have : 1 + w / (4 - w) ≠ 0 := by have := div_nonneg hw.1 h4.le; linarith
    unfold rv
    rw [div_eq_iff this]
    field_simp; ring
  have hs' := (flat_adm h hs r).2 (by rwa [es])
  have no : ¬ (World.game l.flat 3).Out η (!r) := by
    rintro ⟨x, hx, hb⟩
    have hx3 : x ∈ Icc (0:ℝ) 3 := hx.1
    have k := hb _ _ hs'
    rw [flat_pay h hs, flat_pay h hx3, es] at k
    exact absurd (H _ (rv_mem hx3) ((flat_adm h hx3 (!r)).1 hx)) (not_lt.2 k)
  rw [World.only_iff reg]
  refine ⟨?_, no⟩
  have ex := Game.exists_opt (World.game_regular reg) (World.surplus_cont reg) (show Continuous (World.game l.flat 3).G from continuous_id) hη
  cases r
  · exact ex.resolve_left no
  · exact ex.resolve_right no

/-- Threshold revenue `1/2`, cost difference 1. -/
noncomputable def f1 : Bent := ⟨5 / 2, 1, 1 / 2, 2 / 3⟩
/-- Threshold revenue 2, cost difference `3/2`. -/
noncomputable def f2 : Bent := ⟨13 / 4, 3 / 2, 2, 1 / 2⟩

lemma f1_ok : f1.Ok := by constructor <;> norm_num [f1]
lemma f2_ok : f2.Ok := by constructor <;> norm_num [f2]

/-- **Default, repayment, default** with constant surplus per unit of revenue. -/
theorem flat_DRD : f1.flat.Only 0 false ∧ f1.flat.Only 1 true ∧ f1.flat.Only 3 false := by
  refine ⟨?_, ?_, ?_⟩
  · refine flat_only f1_ok le_rfl (w := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [f1]) fun v hv hr => ?_
    have : v ≤ 1 / 2 := by simpa [f1] using hr
    norm_num [flatVal, f1]; linarith
  · refine flat_only f1_ok zero_le_one (w := 0) ⟨le_rfl, by norm_num⟩ (by norm_num [f1]) fun v hv hr => ?_
    norm_num [flatVal, f1]
  · refine flat_only f1_ok (by norm_num) (w := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num [f1]) fun v hv hr => ?_
    norm_num [flatVal, f1]; linarith [hv.1]

/-- **Repayment, default, repayment** with constant surplus per unit of revenue. -/
theorem flat_RDR : f2.flat.Only 0 true ∧ f2.flat.Only 1 false ∧ f2.flat.Only 2 true := by
  refine ⟨?_, ?_, ?_⟩
  · refine flat_only f2_ok le_rfl (w := 2) ⟨by norm_num, by norm_num⟩ (by norm_num [f2]) fun v hv hr => ?_
    norm_num [flatVal, f2]; linarith [hv.2]
  · refine flat_only f2_ok zero_le_one (w := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [f2]) fun v hv hr => ?_
    norm_num [flatVal, f2]
  · refine flat_only f2_ok (by norm_num) (w := 0) ⟨le_rfl, by norm_num⟩ (by norm_num [f2]) fun v hv hr => ?_
    have : 2 ≤ v := by simpa [f2] using hr
    norm_num [flatVal, f2]; linarith

lemma flat_not_free (h : l.Ok) (hr : l.rh < 3) : ¬ l.flat.Free 1 3 true := by
  intro hf
  have : (World.game l.flat 3).Adm 3 true := ⟨⟨by norm_num [World.game], le_rfl⟩, by
    have := (World.free_iff (flat_regular h) true).2 hf; exact this⟩
  have := (flat_adm h (x := 3) ⟨by norm_num, le_rfl⟩ true).1 this
  norm_num [rv] at this
  linarith

end Bent

/-- **Constant surplus per unit of revenue: two is the exact bound**, and both patterns with two changes occur. -/
theorem flat_market :
    (∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.κ < W.D.φ0 → ¬ W.Free pf xf true → (World.game W xf).Rising → (World.game W xf).Falling →
      ∀ r, ¬ Changes W.Only 3 r) ∧
    ∀ r, ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧ ¬ W.Free pf xf true ∧ (World.game W xf).Rising ∧
      (World.game W xf).Falling ∧ Changes W.Only 2 r := by
  refine ⟨fun W pf xf zf h hκ h0 => (World.one_direction h hκ h0).2.2, fun r => ?_⟩
  have mk : ∀ l : Bent, l.Ok → l.rh < 3 → l.flat.Regular 1 3 1 ∧ l.flat.Strict ∧ l.flat.D.κ < l.flat.D.φ0 ∧ ¬ l.flat.Free 1 3 true ∧
      (World.game l.flat 3).Rising ∧ (World.game l.flat 3).Falling := by
    intro l h hr
    refine ⟨Bent.flat_regular h, ⟨strictMono_id, continuous_id, ?_⟩, ?_, Bent.flat_not_free h hr, Bent.flat_constant h⟩
    · show 0 < l.α * (l.φ0 + -l.Δ + 1 / 2 * (3 / 2))
      exact mul_pos h.α0 (by linarith [h.owed])
    · show l.φ0 + -l.Δ < l.φ0; linarith [h.Δ0]
  cases r
  · obtain ⟨a, b, c⟩ := Bent.flat_DRD
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mk _ Bent.f1_ok (by norm_num [Bent.f1])
    exact ⟨_, _, _, _, m1, m2, m3, m4, m5, m6, changes_two le_rfl (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 3) a b c⟩
  · obtain ⟨a, b, c⟩ := Bent.flat_RDR
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mk _ Bent.f2_ok (by norm_num [Bent.f2])
    exact ⟨_, _, _, _, m1, m2, m3, m4, m5, m6, changes_two le_rfl (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2) a b c⟩

namespace Lin

/-- Default costlier than the payment by 36, which equals net oil revenue without sanctions; point of indifference at revenue 27. -/
noncomputable def back6 : Lin := ⟨12, 6, 37, -36, 1, 27, 15, 1 / 2, 8 / 17⟩

lemma back6_ok : back6.Ok := by constructor <;> norm_num [back6]
lemma back6_back : Back back6 3 := by refine ⟨back6_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [back6]

/-- **Free revenue at most `φ0 - κ`: the change from repayment to default occurs**, at `η = 1/27`. -/
theorem pattern_RD_back : back6.world.Regular 6 6 1 ∧ back6.world.D.κ < back6.world.D.φ0 ∧
    6 * 6 - back6.world.C 6 ≤ back6.world.D.φ0 - back6.world.D.κ ∧
    (∀ η, 0 ≤ η → η < 1 / 27 → back6.world.Only η true) ∧ (∀ η, 1 / 27 < η → back6.world.Only η false) := by
  have reg := world_regular back6_ok
  rw [show back6.A - back6.cap = 6 by norm_num [back6]] at reg
  have eb : ∀ η, Back.best back6 3 η = max (-(η * 37)) (3 - η * 64) + 4 := by
    intro η; unfold Back.best; norm_num [back6]
  have eo : ∀ η, Back.other back6 3 η = max (3 - η * 28) (6 - η * 37) := by
    intro η; unfold Back.other; norm_num [back6]
  refine ⟨reg, by norm_num [back6, world, debtor], by norm_num [back6, world, debtor], fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · rw [back6_back.repay_iff h0, eb, eo]
    have := le_max_right (-(η * 37)) (3 - η * 64)
    exact max_lt (by linarith) (by linarith)
  · rw [back6_back.default_iff (by linarith), eb, eo]
    have := le_max_right (3 - η * 28) (6 - η * 37)
    have k : max (-(η * 37)) (3 - η * 64) < 2 - η * 37 := max_lt (by linarith) (by linarith)
    linarith

end Lin

end QR01
