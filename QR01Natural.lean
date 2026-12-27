import QR01Closed
import QR01Main

/-!
# Q-R01, concave total demand: the complete answer when default costs more now

With concave total demand and a debtor that defaults without sanctions, `finer_primitive` says which pieces of the pattern repayment, default,
repayment, default are possible. Here every remaining piece is realised by an economy with linear demand, so
the classification is sharp. The payoffs with linear demand are given in closed form.
-/

open Set

namespace QR01

namespace Lin

variable {l : Lin} {xl η : ℝ}

/-- Repayment costs less now, and `xl` is the largest quantity at which revenue is low enough for repayment; the debtor defaults without sanctions. -/
structure Back (l : Lin) (xl : ℝ) : Prop where
  ok : l.Ok
  sooner : l.Δ < 0
  root : xl * (l.A - xl) = l.rh
  nonneg : 0 ≤ xl
  lower : 2 * xl ≤ l.A
  below : xl < l.cap
  above : l.rh < l.cap * (l.A - l.cap)

namespace Back

/-- Payoff of the best repayment, less one: embargo or the quantity `xl`. -/
noncomputable def best (l : Lin) (xl η : ℝ) : ℝ :=
  max (-(η * (l.e - l.Δ))) (xl - η * (l.e + l.rh - l.Δ)) + l.α * (l.φ0 + l.Δ + 1 / 2 * l.B)

/-- Payoff of the best default, less one: the quantity `xl` or the free quantity. -/
noncomputable def other (l : Lin) (xl η : ℝ) : ℝ :=
  max (xl - η * (l.e + l.rh)) (l.cap - η * (l.e + l.cap * (l.A - l.cap)))

variable (h : Back l xl)
include h

lemma repay_set {x : ℝ} (hx : x ∈ Icc 0 l.cap) (hv : 0 ≤ l.Δ * (x * (l.A - x) - l.rh)) : x ≤ xl := by
  have h1 : x * (l.A - x) - l.rh ≤ 0 := by by_contra hc; nlinarith [h.sooner, not_le.1 hc]
  by_contra hc
  have h2 := not_le.1 hc
  have h3 := h.root; have h4 := h.above; have h5 := h.lower; have h6 := hx.2
  have a1 : l.A ≤ x + xl := by by_contra hn; nlinarith [not_le.1 hn]
  have a2 : l.cap + xl < l.A := by by_contra hn; nlinarith [not_lt.1 hn, h.below]
  linarith

lemma default_set {x : ℝ} (hv : l.Δ * (x * (l.A - x) - l.rh) ≤ 0) : xl ≤ x := by
  have h1 : 0 ≤ x * (l.A - x) - l.rh := by by_contra hc; nlinarith [h.sooner, not_le.1 hc]
  by_contra hc
  nlinarith [h.root, h.lower, not_le.1 hc]

lemma repay_le (hη : 0 ≤ η) {x : ℝ} (hx : x ∈ Icc 0 l.cap) (hv : 0 ≤ l.Δ * (x * (l.A - x) - l.rh)) : l.linPay η x true ≤ 1 + best l xl η := by
  have h1 := h.repay_set hx hv
  have k1 := le_max_left (-(η * (l.e - l.Δ))) (xl - η * (l.e + l.rh - l.Δ))
  have k2 := le_max_right (-(η * (l.e - l.Δ))) (xl - η * (l.e + l.rh - l.Δ))
  unfold linPay best
  simp only [ite_true]
  obtain ⟨M, eM⟩ : ∃ M, M = max (-(η * (l.e - l.Δ))) (xl - η * (l.e + l.rh - l.Δ)) := ⟨_, rfl⟩
  rw [← eM] at k1 k2 ⊢
  rw [← h.root] at k2
  rcases h.nonneg.eq_or_lt with e | e
  · have : x = 0 := le_antisymm (by rw [e]; exact h1) hx.1
    subst this; linarith
  · have : xl * (x - η * (l.e + x * (l.A - x) - l.Δ)) ≤ xl * M := by
      nlinarith [mul_nonneg hx.1 (sub_nonneg.2 k2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 k1),
        mul_nonneg hη (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 h1)) e.le)]
    linarith [le_of_mul_le_mul_left this e]

lemma default_le (hη : 0 ≤ η) {x : ℝ} (hx : x ∈ Icc 0 l.cap) (hv : l.Δ * (x * (l.A - x) - l.rh) ≤ 0) : l.linPay η x false ≤ 1 + other l xl η := by
  have h1 := h.default_set hv
  have k1 := le_max_left (xl - η * (l.e + l.rh)) (l.cap - η * (l.e + l.cap * (l.A - l.cap)))
  have k2 := le_max_right (xl - η * (l.e + l.rh)) (l.cap - η * (l.e + l.cap * (l.A - l.cap)))
  unfold linPay other
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨M, eM⟩ : ∃ M, M = max (xl - η * (l.e + l.rh)) (l.cap - η * (l.e + l.cap * (l.A - l.cap))) := ⟨_, rfl⟩
  rw [← eM] at k1 k2 ⊢
  rw [← h.root] at k1
  have e := sub_pos.2 h.below
  have : (l.cap - xl) * (x - η * (l.e + x * (l.A - x))) ≤ (l.cap - xl) * M := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 k2), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 k1),
      mul_nonneg hη (mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.2)) e.le)]
  linarith [le_of_mul_le_mul_left this e]

lemma repay_at : ∃ x ∈ Icc 0 l.cap, 0 ≤ l.Δ * (x * (l.A - x) - l.rh) ∧ l.linPay η x true = 1 + best l xl η := by
  unfold best
  rcases max_choice (-(η * (l.e - l.Δ))) (xl - η * (l.e + l.rh - l.Δ)) with e | e <;> rw [e]
  · refine ⟨0, ⟨le_rfl, h.ok.cap0.le⟩, by nlinarith [h.sooner, h.ok.rh0], ?_⟩
    unfold linPay; simp only [ite_true]; ring
  · refine ⟨xl, ⟨h.nonneg, h.below.le⟩, by rw [h.root]; simp, ?_⟩
    unfold linPay; rw [h.root]; simp only [ite_true]; ring

lemma default_at : ∃ x ∈ Icc 0 l.cap, l.Δ * (x * (l.A - x) - l.rh) ≤ 0 ∧ l.linPay η x false = 1 + other l xl η := by
  unfold other
  rcases max_choice (xl - η * (l.e + l.rh)) (l.cap - η * (l.e + l.cap * (l.A - l.cap))) with e | e <;> rw [e]
  · refine ⟨xl, ⟨h.nonneg, h.below.le⟩, by rw [h.root]; simp, ?_⟩
    unfold linPay; rw [h.root]; simp only [Bool.false_eq_true, ite_false]; ring
  · refine ⟨l.cap, ⟨h.ok.cap0.le, le_rfl⟩, by nlinarith [h.sooner, h.above], ?_⟩
    unfold linPay; simp only [Bool.false_eq_true, ite_false]; ring

/-- The weights at which repayment is the only outcome. -/
theorem repay_iff (hη : 0 ≤ η) : l.world.Only η true ↔ other l xl η < best l xl η := by
  constructor
  · intro ho
    obtain ⟨x, hx, hv, ex⟩ := h.default_at (η := η)
    obtain ⟨q, p, z, hp⟩ := reach h.ok hx (r := false) (by simpa using hv)
    obtain ⟨q', p', x', z', hp', hlt⟩ := World.only_lt ho hp
    have a := play_iff h.ok hp
    have b := play_iff h.ok hp'
    change l.world.welfare η p x z false < _ at hlt
    rw [a.2.2 η, b.2.2 η, ex] at hlt
    linarith [h.repay_le hη b.1 (by simpa using b.2.1)]
  · intro H
    obtain ⟨x, hx, hv, ex⟩ := h.repay_at (η := η)
    refine only_of h.ok hx (by simpa using hv) (fun y hy hyv => ?_) (fun y hy hyv => ?_)
    · rw [ex]; exact h.repay_le hη hy (by simpa using hyv)
    · rw [ex]; have := h.default_le hη hy (by simpa using hyv)
      simp only [Bool.not_true]; linarith

/-- The weights at which default is the only outcome. -/
theorem default_iff (hη : 0 ≤ η) : l.world.Only η false ↔ best l xl η < other l xl η := by
  constructor
  · intro ho
    obtain ⟨x, hx, hv, ex⟩ := h.repay_at (η := η)
    obtain ⟨q, p, z, hp⟩ := reach h.ok hx (r := true) (by simpa using hv)
    obtain ⟨q', p', x', z', hp', hlt⟩ := World.only_lt (r := false) ho hp
    have a := play_iff h.ok hp
    have b := play_iff h.ok hp'
    change l.world.welfare η p x z true < _ at hlt
    rw [a.2.2 η, b.2.2 η, ex] at hlt
    linarith [h.default_le hη b.1 (by simpa using b.2.1)]
  · intro H
    obtain ⟨x, hx, hv, ex⟩ := h.default_at (η := η)
    refine only_of h.ok hx (by simpa using hv) (fun y hy hyv => ?_) (fun y hy hyv => ?_)
    · rw [ex]; exact h.default_le hη hy (by simpa using hyv)
    · rw [ex]; have := h.repay_le hη hy (by simpa using hyv)
      simp only [Bool.not_false]; linarith

end Back

/-- Point of indifference at revenue 27, default costlier by 20. -/
noncomputable def back4 : Lin := ⟨12, 6, 21, -20, 1, 27, 15, 1 / 2, 8 / 17⟩
/-- Point of indifference at revenue 20, default costlier by 15. -/
noncomputable def back5 : Lin := ⟨12, 6, 16, -15, 1, 20, 15, 1 / 2, 4 / 17⟩

lemma back4_ok : back4.Ok := by constructor <;> norm_num [back4]
lemma back5_ok : back5.Ok := by constructor <;> norm_num [back5]
lemma back4_back : Back back4 3 := by refine ⟨back4_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [back4]
lemma back5_back : Back back5 2 := by refine ⟨back5_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [back5]

/-- Repayment, default, repayment although the debtor defaults without sanctions. -/
theorem pattern_RDR_free : back4.world.Regular 6 6 1 ∧
    (∀ η, 0 ≤ η → η < 1 / 11 → back4.world.Only η true) ∧ (∀ η, 1 / 11 < η → η < 1 / 8 → back4.world.Only η false) ∧
    (∀ η, 1 / 8 < η → back4.world.Only η true) := by
  have reg := world_regular back4_ok
  rw [show back4.A - back4.cap = 6 by norm_num [back4]] at reg
  have eb : ∀ η, Back.best back4 3 η = max (-(η * 21)) (3 - η * 48) + 4 := by
    intro η; unfold Back.best; norm_num [back4]
  have eo : ∀ η, Back.other back4 3 η = max (3 - η * 28) (6 - η * 37) := by
    intro η; unfold Back.other; norm_num [back4]
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · rw [back4_back.repay_iff h0, eb, eo]
    have := le_max_right (-(η * 21)) (3 - η * 48)
    exact max_lt (by linarith) (by linarith)
  · rw [back4_back.default_iff (by linarith), eb, eo]
    have := le_max_right (3 - η * 28) (6 - η * 37)
    have k : max (-(η * 21)) (3 - η * 48) < 2 - η * 37 := max_lt (by linarith) (by linarith)
    linarith
  · rw [back4_back.repay_iff (by linarith), eb, eo]
    have := le_max_left (-(η * 21)) (3 - η * 48)
    exact max_lt (by linarith) (by linarith)

/-- Default, then repayment at all larger weights. -/
theorem pattern_DR_back : back5.world.Regular 6 6 1 ∧
    (∀ η, 0 ≤ η → η < 4 / 21 → back5.world.Only η false) ∧ (∀ η, 4 / 21 < η → back5.world.Only η true) := by
  have reg := world_regular back5_ok
  rw [show back5.A - back5.cap = 6 by norm_num [back5]] at reg
  have eb : ∀ η, Back.best back5 2 η = max (-(η * 16)) (2 - η * 36) + 2 := by
    intro η; unfold Back.best; norm_num [back5]
  have eo : ∀ η, Back.other back5 2 η = max (2 - η * 21) (6 - η * 37) := by
    intro η; unfold Back.other; norm_num [back5]
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · rw [back5_back.default_iff h0, eb, eo]
    have := le_max_right (2 - η * 21) (6 - η * 37)
    have k : max (-(η * 16)) (2 - η * 36) < 4 - η * 37 := max_lt (by linarith) (by linarith)
    linarith
  · rw [back5_back.repay_iff (by linarith), eb, eo]
    have := le_max_left (-(η * 16)) (2 - η * 36)
    exact max_lt (by linarith) (by linarith)

end Lin

namespace World

/-- Default costs more now, the debtor defaults without sanctions, total demand is concave in the price. -/
structure Natural (W : World) (pf xf zf : ℝ) : Prop where
  regular : W.Regular pf xf zf
  strict : W.Strict
  sooner : W.D.κ < W.D.φ0
  free : ¬ W.Free pf xf true
  concave : W.ConcaveTotal pf

/-- The debtor would default even with `φ0 - κ` less oil revenue than without sanctions. -/
def High (W : World) (pf xf : ℝ) : Prop := W.D.Best false (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ))

/-- The debtor would repay with oil revenue `φ0 - κ`. -/
def Low (W : World) : Prop := W.D.Best true (W.D.y0 + (W.D.φ0 - W.D.κ))

end World

lemma Lin.natural {l : Lin} {xl : ℝ} (h : l.Back xl) (hA : 1 / 2 * l.B + (l.φ0 + l.Δ) > 0) (hα : 0 < l.α) :
    World.Natural l.world (l.A - l.cap) l.cap 1 := by
  have ok := h.ok
  have reg := Lin.world_regular ok
  refine ⟨reg, ⟨strictMono_id, continuous_id, ?_⟩, ?_, fun hf => ?_, ?_⟩
  · show 0 < l.α * (l.φ0 + l.Δ + 1 / 2 * l.B)
    exact mul_pos hα (by linarith)
  · show l.φ0 + l.Δ < l.φ0; linarith [h.sooner]
  · have := (Lin.free_iff_lin ok true).1 hf
    simp only [ite_true] at this
    nlinarith [h.sooner, h.above]
  · refine World.concaveTotal_of_inelastic (zf := 1) reg.free.price (fun p z h1 h2 hb => ?_) ?_
    · have e : l.world.price 0 = l.A := by
        refine (World.price_unique reg (x := 0) (p := l.A) (z := 1) ⟨le_rfl, ok.cap0.le⟩ (by linarith [ok.cap0, ok.capA]) ?_ ?_).symm
        · exact (Lin.buys_iff ok (by linarith [ok.cap0, ok.capA]) le_rfl 1).2 rfl
        · show (1:ℝ) + (l.A - l.A - 1) = 0; ring
      rw [e] at h2
      exact (Lin.buys_iff ok (by linarith [ok.capA]) h2 z).1 hb
    · refine ⟨convex_Ioi _, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
      show s * (l.A - x - 1) + t * (l.A - y - 1) = l.A - (s * x + t * y) - 1
      linear_combination (l.A - 1) * hst

lemma Lin.high_iff {l : Lin} (h : l.Ok) (hv : -l.Δ ≤ l.cap * (l.A - l.cap)) :
    World.High l.world (l.A - l.cap) l.cap ↔ l.Δ * (l.cap * (l.A - l.cap) + l.Δ - l.rh) ≤ 0 := by
  have := Lin.best_iff h (v := l.cap * (l.A - l.cap) + l.Δ) (by linarith) false
  simp only [Bool.false_eq_true, ite_false] at this
  rw [← this]
  unfold World.High
  have e : l.world.D.y0 + ((l.A - l.cap) * l.cap - l.world.C l.cap) - (l.world.D.φ0 - l.world.D.κ) = l.debtor.y0 + (l.cap * (l.A - l.cap) + l.Δ) := by
    show l.debtor.y0 + ((l.A - l.cap) * l.cap - 0) - (l.φ0 - (l.φ0 + l.Δ)) = _
    ring
  rw [e]; exact Iff.rfl

lemma Lin.low_iff {l : Lin} (h : l.Ok) (hΔ : l.Δ ≤ 0) : World.Low l.world ↔ 0 ≤ l.Δ * (-l.Δ - l.rh) := by
  have := Lin.best_iff h (v := -l.Δ) (by linarith) true
  simp only [ite_true] at this
  rw [← this]
  unfold World.Low
  have e : l.world.D.y0 + (l.world.D.φ0 - l.world.D.κ) = l.debtor.y0 + -l.Δ := by
    show l.debtor.y0 + (l.φ0 - (l.φ0 + l.Δ)) = _
    ring
  rw [e]; exact Iff.rfl

/-- **Concave total demand: the complete and sharp answer when default costs more now and the debtor defaults without sanctions.** Two properties
of the debtor, `High` and `Low`, decide which patterns are possible, for every increasing damage function and every benefit from oil.
Each of the four longest patterns occurs. -/
theorem natural_market :
    (∀ W pf xf zf, World.Natural W pf xf zf →
      (¬ Changes W.Only 4 true ∧ ¬ Changes W.Only 3 false) ∧
      (W.High pf xf → ¬ Changes W.Only 2 true) ∧ (W.Low → ¬ Changes W.Only 2 false) ∧ (W.High pf xf → W.Low → ¬ Changes W.Only 1 true)) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ ¬ W.High pf xf ∧ ¬ W.Low ∧ Changes W.Only 3 true) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ W.High pf xf ∧ ¬ W.Low ∧ Changes W.Only 2 false) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ ¬ W.High pf xf ∧ W.Low ∧ Changes W.Only 2 true) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ W.High pf xf ∧ W.Low ∧ Changes W.Only 1 false) := by
  refine ⟨fun W pf xf zf h => ⟨World.three_changes_primitive h.regular h.sooner h.free h.concave, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := World.finer_primitive h.regular h.sooner h.free h.concave
    exact ⟨f1, f2, fun a b => (f3 a b).1⟩
  · obtain ⟨-, a, b, c, d⟩ := Lin.pattern_RDRD
    have hb : Lin.Back Lin.back3 3 := by refine ⟨Lin.back3_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Lin.back3]
    refine ⟨_, _, _, _, Lin.natural hb (by norm_num [Lin.back3]) (by norm_num [Lin.back3]), ?_, ?_,
      changes_three (a := 0) (b := 1 / 10) (c := 1 / 2) (d := 2) le_rfl (by norm_num) (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num) (by norm_num)) (d 2 (by norm_num))⟩
    · rw [Lin.high_iff hb.ok (by norm_num [Lin.back3])]; norm_num [Lin.back3]
    · rw [Lin.low_iff hb.ok (by norm_num [Lin.back3])]; norm_num [Lin.back3]
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_DRD_back
    have hb : Lin.Back Lin.back2 1 := by refine ⟨Lin.back2_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Lin.back2]
    refine ⟨_, _, _, _, Lin.natural hb (by norm_num [Lin.back2]) (by norm_num [Lin.back2]), ?_, ?_,
      changes_two (a := 0) (b := 1 / 2) (c := 1) le_rfl (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num))⟩
    · rw [Lin.high_iff hb.ok (by norm_num [Lin.back2])]; norm_num [Lin.back2]
    · rw [Lin.low_iff hb.ok (by norm_num [Lin.back2])]; norm_num [Lin.back2]
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_RDR_free
    have hb := Lin.back4_back
    refine ⟨_, _, _, _, Lin.natural hb (by norm_num [Lin.back4]) (by norm_num [Lin.back4]), ?_, ?_,
      changes_two (a := 0) (b := 1 / 10) (c := 1) le_rfl (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num))⟩
    · rw [Lin.high_iff hb.ok (by norm_num [Lin.back4])]; norm_num [Lin.back4]
    · rw [Lin.low_iff hb.ok (by norm_num [Lin.back4])]; norm_num [Lin.back4]
  · obtain ⟨-, a, b⟩ := Lin.pattern_DR_back
    have hb := Lin.back5_back
    refine ⟨_, _, _, _, Lin.natural hb (by norm_num [Lin.back5]) (by norm_num [Lin.back5]), ?_, ?_,
      changes_one (a := 0) (b := 1) le_rfl (by norm_num) (a 0 le_rfl (by norm_num)) (b _ (by norm_num))⟩
    · rw [Lin.high_iff hb.ok (by norm_num [Lin.back5])]; norm_num [Lin.back5]
    · rw [Lin.low_iff hb.ok (by norm_num [Lin.back5])]; norm_num [Lin.back5]

end QR01
