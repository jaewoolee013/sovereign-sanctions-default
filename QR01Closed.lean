import QR01Patterns
import Mathlib.Tactic.IntervalCases

/-!
# Q-R01, closed form with linear demand

When repayment costs more now than default and the debtor defaults without sanctions, the weights at which each outcome is the only one, and the
exact parameter ranges for every pattern of changes, are given by strict polynomial inequalities in the primitives. Hence every pattern that
occurs at some parameter vector also occurs at all nearby ones.
-/

open Set

namespace QR01

lemma changes_one_iff {O : ℝ → Bool → Prop} {r : Bool} : Changes O 1 r ↔ ∃ a b, 0 ≤ a ∧ a < b ∧ O a r ∧ O b (!r) := by
  constructor
  · rintro ⟨η, h1, h2, h3⟩
    exact ⟨η 0, η 1, h2, h1 0 1 zero_lt_one le_rfl, by simpa using h3 0 (by norm_num), by simpa using h3 1 le_rfl⟩
  · rintro ⟨a, b, h1, h2, h3, h4⟩
    refine ⟨fun i => if i = 0 then a else b, fun i j hij hj => ?_, by simpa using h1, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa using h2
    · interval_cases i
      · simpa using h3
      · simpa using h4

lemma changes_two_iff {O : ℝ → Bool → Prop} {r : Bool} :
    Changes O 2 r ↔ ∃ a b c, 0 ≤ a ∧ a < b ∧ b < c ∧ O a r ∧ O b (!r) ∧ O c r := by
  constructor
  · rintro ⟨η, h1, h2, h3⟩
    exact ⟨η 0, η 1, η 2, h2, h1 0 1 (by omega) (by omega), h1 1 2 (by omega) le_rfl, by simpa using h3 0 (by omega),
      by simpa using h3 1 (by omega), by simpa using h3 2 le_rfl⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun i j hij hj => ?_, by simpa using h1, fun i hi => ?_⟩
    · have hi : i ≤ 1 := by omega
      interval_cases i <;> interval_cases j <;> simp <;> linarith
    · interval_cases i
      · simpa using h4
      · simpa using h5
      · simpa using h6

namespace World

lemma only_lt {W : World} {η : ℝ} {r : Bool} (h : W.Only η r) {q p x z : ℝ} (hp : W.Play q p x z (!r)) :
    ∃ q' p' x' z', W.Play q' p' x' z' r ∧ W.welfare η p x z (!r) < W.welfare η p' x' z' r := by
  obtain ⟨⟨q', p', x', z', h1, h2⟩, h3⟩ := h
  refine ⟨q', p', x', z', h1, lt_of_not_ge fun hc => h3 ⟨q, p, x, z, hp, fun a b c d s hs => (h2 a b c d s hs).trans hc⟩⟩

end World

namespace Lin

variable {l : Lin} {xh η : ℝ}

/-- Oil surplus at the largest quantity that induces repayment, plus the debt service then received. -/
noncomputable def gain (l : Lin) (xh : ℝ) : ℝ := xh + l.α * (l.φ0 + l.Δ + 1 / 2 * l.B)

/-- The case treated here: repayment costs more now, and `xh` is the largest quantity at which revenue reaches the debtor's threshold; it is
smaller than the free quantity, so the debtor defaults without sanctions. -/
structure Front (l : Lin) (xh : ℝ) : Prop where
  ok : l.Ok
  later : 0 < l.Δ
  root : xh * (l.A - xh) = l.rh
  upper : l.A ≤ 2 * xh
  below : xh < l.cap

namespace Front

lemma le_xh (h : Front l xh) {x : ℝ} (hv : 0 ≤ l.Δ * (x * (l.A - x) - l.rh)) : x ≤ xh := by
  by_contra hc
  have h1 := h.root; have h2 := h.upper; have h3 := h.later
  have h4 : 0 ≤ x * (l.A - x) - l.rh := nonneg_of_mul_nonneg_right hv h3
  nlinarith [not_le.1 hc]

lemma pos (h : Front l xh) : 0 < xh := by linarith [h.upper, h.ok.cap0, h.ok.capA]

lemma free_lt (h : Front l xh) : l.cap * (l.A - l.cap) < l.rh := by
  nlinarith [h.root, h.upper, h.below]

lemma repay_le (h : Front l xh) (hη : 0 ≤ η) {x : ℝ} (hv : 0 ≤ l.Δ * (x * (l.A - x) - l.rh)) : l.linPay η x true ≤ l.linPay η xh true := by
  have h1 := h.le_xh hv
  have h4 : 0 ≤ x * (l.A - x) - l.rh := nonneg_of_mul_nonneg_right hv h.later
  unfold linPay
  rw [h.root]
  simp only [ite_true]
  nlinarith [mul_nonneg hη h4]

/-- A default payoff is at most the interpolation between the embargo and the free quantity. -/
lemma default_le (h : Front l xh) (hη : 0 ≤ η) {x : ℝ} (hx : x ∈ Icc 0 l.cap) :
    l.cap * l.linPay η x false ≤ (l.cap - x) * l.linPay η 0 false + x * l.linPay η l.cap false := by
  unfold linPay
  simp only [Bool.false_eq_true, ite_false]
  nlinarith [mul_nonneg hη (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) h.ok.cap0.le)]

lemma repay_play (h : Front l xh) : ∃ q p z, l.world.Play q p xh z true :=
  reach h.ok ⟨h.pos.le, h.below.le⟩ (by simp only [ite_true]; rw [h.root]; simp)

lemma free_play (h : Front l xh) : ∃ q p z, l.world.Play q p l.cap z false :=
  reach h.ok ⟨h.ok.cap0.le, le_rfl⟩ (by
    simp only [Bool.false_eq_true, ite_false]; nlinarith [h.free_lt, h.later])

lemma embargo_play (h : Front l xh) : ∃ q p z, l.world.Play q p 0 z false :=
  reach h.ok ⟨le_rfl, h.ok.cap0.le⟩ (by
    simp only [Bool.false_eq_true, ite_false]; nlinarith [h.ok.rh0, h.later])

/-- The weights at which repayment is the only outcome. -/
theorem repay_iff (h : Front l xh) (hη : 0 ≤ η) : l.world.Only η true ↔
    η * (l.rh - l.Δ - l.cap * (l.A - l.cap)) < l.gain xh - l.cap ∧ η * (l.rh - l.Δ) < l.gain xh := by
  have e1 : l.linPay η xh true = 1 + l.gain xh - η * (l.e + l.rh - l.Δ) := by
    unfold linPay gain; rw [h.root]; simp only [ite_true]; ring
  have e2 : l.linPay η l.cap false = 1 + l.cap - η * (l.e + l.cap * (l.A - l.cap)) := by
    unfold linPay; simp only [Bool.false_eq_true, ite_false]; ring
  have e3 : l.linPay η 0 false = 1 - η * l.e := by
    unfold linPay; simp only [Bool.false_eq_true, ite_false]; ring
  constructor
  · intro ho
    have key : ∀ x, (∃ q p z, l.world.Play q p x z false) → l.linPay η x false < l.linPay η xh true := by
      rintro x ⟨q, p, z, hp⟩
      obtain ⟨q', p', x', z', hp', hlt⟩ := World.only_lt ho hp
      have a := play_iff h.ok hp
      have b := play_iff h.ok hp'
      change l.world.welfare η p x z false < _ at hlt
      rw [a.2.2 η, b.2.2 η] at hlt
      exact hlt.trans_le (h.repay_le hη b.2.1)
    have k1 := key _ h.free_play
    have k2 := key _ h.embargo_play
    rw [e1, e2] at k1
    rw [e1, e3] at k2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine only_of h.ok ⟨h.pos.le, h.below.le⟩ (by simp only [ite_true]; rw [h.root]; simp) (fun x _ hv => h.repay_le hη hv) (fun x hx _ => ?_)
    have k := h.default_le hη hx
    have k1 : l.linPay η l.cap false < l.linPay η xh true := by rw [e1, e2]; linarith
    have k2 : l.linPay η 0 false < l.linPay η xh true := by rw [e1, e3]; linarith
    show l.linPay η x false < _
    by_contra hc
    have c0 := h.ok.cap0
    rcases hx.1.eq_or_lt with e | e
    · rw [← e] at hc; exact hc k2
    · nlinarith [mul_pos e (sub_pos.2 k1), mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 k2).le, mul_le_mul_of_nonneg_left (not_lt.1 hc) c0.le]

/-- The weights at which default is the only outcome. -/
theorem default_iff (h : Front l xh) (hη : 0 ≤ η) : l.world.Only η false ↔
    l.gain xh - l.cap < η * (l.rh - l.Δ - l.cap * (l.A - l.cap)) ∨ l.gain xh < η * (l.rh - l.Δ) := by
  have e1 : l.linPay η xh true = 1 + l.gain xh - η * (l.e + l.rh - l.Δ) := by
    unfold linPay gain; rw [h.root]; simp only [ite_true]; ring
  have e2 : l.linPay η l.cap false = 1 + l.cap - η * (l.e + l.cap * (l.A - l.cap)) := by
    unfold linPay; simp only [Bool.false_eq_true, ite_false]; ring
  have e3 : l.linPay η 0 false = 1 - η * l.e := by
    unfold linPay; simp only [Bool.false_eq_true, ite_false]; ring
  have c0 := h.ok.cap0
  have ends : ∀ {x m}, x ∈ Icc 0 l.cap → l.linPay η l.cap false ≤ m → l.linPay η 0 false ≤ m → l.linPay η x false ≤ m := by
    intro x m hx k1 k2
    have k := h.default_le hη hx
    by_contra hc
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 k2), mul_lt_mul_of_pos_left (not_le.1 hc) c0]
  constructor
  · intro ho
    obtain ⟨q, p, z, hp⟩ := h.repay_play
    obtain ⟨q', p', x', z', hp', hlt⟩ := World.only_lt (r := false) ho hp
    have a := play_iff h.ok hp
    have b := play_iff h.ok hp'
    change l.world.welfare η p xh z true < _ at hlt
    rw [a.2.2 η, b.2.2 η] at hlt
    by_contra hn
    push Not at hn
    refine absurd hlt (not_lt.2 (ends b.1 ?_ ?_))
    · rw [e1, e2]; linarith [hn.1]
    · rw [e1, e3]; linarith [hn.2]
  · intro H
    have hd1 : l.Δ * (l.cap * (l.A - l.cap) - l.rh) ≤ 0 := by nlinarith [h.free_lt, h.later]
    have hd0 : l.Δ * (0 * (l.A - 0) - l.rh) ≤ 0 := by nlinarith [h.ok.rh0, h.later]
    rcases le_total (l.linPay η 0 false) (l.linPay η l.cap false) with c | c
    · refine only_of h.ok (xs := l.cap) ⟨c0.le, le_rfl⟩ (by simpa using hd1) (fun x hx _ => ends hx le_rfl c) (fun x hx hv => ?_)
      refine (h.repay_le hη (by simpa using hv)).trans_lt ?_
      rw [e2, e3] at c
      rw [e1, e2]
      rcases H with H | H <;> linarith
    · refine only_of h.ok (xs := 0) ⟨le_rfl, c0.le⟩ (by simpa using hd0) (fun x hx _ => ends hx c le_rfl) (fun x hx hv => ?_)
      refine (h.repay_le hη (by simpa using hv)).trans_lt ?_
      rw [e2, e3] at c
      rw [e1, e3]
      rcases H with H | H <;> linarith

end Front

/-- The single inequality that decides whether sanctions that make the debtor repay are ever worthwhile when `gain < cap`. -/
def Worth (l : Lin) (xh : ℝ) : Prop :=
  (l.cap - l.gain xh) * (l.rh - l.Δ) < l.gain xh * (l.cap * (l.A - l.cap) + l.Δ - l.rh)

namespace Front

lemma gain_pos (h : Front l xh) : 0 < l.gain xh := by
  have := mul_nonneg h.ok.α0 h.ok.owed
  unfold gain; linarith [h.pos]

lemma vf_pos (h : Front l xh) : 0 < l.cap * (l.A - l.cap) := mul_pos h.ok.cap0 (sub_pos.2 h.ok.capA)

/-- Repayment is the only outcome for some weight, when it is not at weight zero. -/
lemma worth_iff (h : Front l xh) (hK : l.gain xh ≤ l.cap) :
    (∃ b, 0 ≤ b ∧ l.world.Only b true) ↔ Worth l xh := by
  have hK0 := h.gain_pos; have hv := h.vf_pos
  obtain ⟨K, eK⟩ : ∃ K, K = l.gain xh := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = l.cap * (l.A - l.cap) := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m, m = l.rh - l.Δ := ⟨_, rfl⟩
  have hw : Worth l xh ↔ (l.cap - K) * m < K * (v - m) := by
    unfold Worth; rw [← eK, ← ev, ← em, show v + l.Δ - l.rh = v - m by rw [em]; ring]
  rw [hw]
  rw [← eK] at hK hK0
  rw [← ev] at hv
  constructor
  · rintro ⟨b, hb, ho⟩
    obtain ⟨h1, h2⟩ := (h.repay_iff hb).1 ho
    rw [← eK, ← ev, ← em] at h1
    rw [← eK, ← em] at h2
    -- `cap - K < b (v - m)` and `b m < K`
    have hvm : 0 < b * (v - m) := by nlinarith
    have hb0 : 0 < b := lt_of_le_of_ne hb fun e => by rw [← e] at hvm; simp at hvm
    have hvm' : 0 < v - m := by by_contra hc; nlinarith [not_lt.1 hc]
    rcases le_or_gt m 0 with c | c
    · nlinarith [mul_pos hK0 hvm', mul_nonneg (sub_nonneg.2 hK) (neg_nonneg.2 c)]
    · have := mul_lt_mul_of_pos_right h1 c
      have := mul_lt_mul_of_pos_left h2 hvm'
      nlinarith
  · intro H
    have hvm' : 0 < v - m := by
      by_contra hc
      have : 0 < m := by linarith [not_lt.1 hc]
      nlinarith [mul_nonneg (sub_nonneg.2 hK) this.le, mul_nonneg hK0.le (sub_nonneg.2 (not_lt.1 hc))]
    obtain ⟨b, hb1, hb2⟩ : ∃ b, (l.cap - K) / (v - m) < b ∧ b * m < K := by
      rcases le_or_gt m 0 with c | c
      · refine ⟨(l.cap - K) / (v - m) + 1, by linarith, ?_⟩
        have : 0 ≤ (l.cap - K) / (v - m) := div_nonneg (sub_nonneg.2 hK) hvm'.le
        nlinarith
      · obtain ⟨b, b1, b2⟩ := exists_between (show (l.cap - K) / (v - m) < K / m by rw [div_lt_div_iff₀ hvm' c]; exact H)
        exact ⟨b, b1, by rwa [lt_div_iff₀ c] at b2⟩
    have hb0 : 0 ≤ b := (div_nonneg (sub_nonneg.2 hK) hvm'.le).trans hb1.le
    refine ⟨b, hb0, (h.repay_iff hb0).2 ?_⟩
    rw [div_lt_iff₀ hvm'] at hb1
    rw [← eK, ← ev, ← em]
    exact ⟨by linarith, hb2⟩

/-- Default is the only outcome for all large weights if `Δ < rh`. -/
lemma late (h : Front l xh) (hm : l.Δ < l.rh) (b : ℝ) : ∃ c, b < c ∧ 0 ≤ c ∧ l.world.Only c false := by
  have hK0 := h.gain_pos
  have hm' : 0 < l.rh - l.Δ := sub_pos.2 hm
  refine ⟨max b 0 + l.gain xh / (l.rh - l.Δ) + 1, ?_, ?_, ?_⟩
  · have := le_max_left b 0; have := div_pos hK0 hm'; linarith
  · have := le_max_right b 0; have := div_pos hK0 hm'; linarith
  · have h1 := le_max_right b 0; have h2 := div_pos hK0 hm'
    refine (h.default_iff (by linarith)).2 (Or.inr ?_)
    have : l.gain xh / (l.rh - l.Δ) * (l.rh - l.Δ) = l.gain xh := div_mul_cancel₀ _ hm'.ne'
    nlinarith

/-- **Default first, then repayment** at some larger weight: exactly if `gain < cap` and `Worth`. -/
theorem reversal_iff (h : Front l xh) : Changes l.world.Only 1 false ↔ l.gain xh < l.cap ∧ Worth l xh := by
  rw [changes_one_iff]
  constructor
  · rintro ⟨a, b, ha, hab, h1, h2⟩
    have k1 := (h.default_iff ha).1 h1
    have k2 := (h.repay_iff (ha.trans hab.le)).1 h2
    have hK : l.gain xh < l.cap := by
      by_contra hc
      rcases k1 with k | k
      · have : 0 < l.rh - l.Δ - l.cap * (l.A - l.cap) := by
          by_contra hn; nlinarith [mul_nonneg ha (neg_nonneg.2 (not_lt.1 hn))]
        nlinarith [k2.1]
      · have : 0 < l.rh - l.Δ := by
          by_contra hn; nlinarith [mul_nonneg ha (neg_nonneg.2 (not_lt.1 hn)), h.gain_pos]
        nlinarith [k2.2]
    exact ⟨hK, (h.worth_iff hK.le).1 ⟨b, ha.trans hab.le, h2⟩⟩
  · rintro ⟨hK, hw⟩
    obtain ⟨b, hb, ho⟩ := (h.worth_iff hK.le).2 hw
    have h0 : l.world.Only 0 false := (h.default_iff le_rfl).2 (Or.inl (by rw [zero_mul]; linarith))
    refine ⟨0, b, le_rfl, lt_of_le_of_ne hb fun e => ?_, h0, ho⟩
    subst e
    exact h0.2 ho.1

/-- **Repayment first, then default:** exactly if `Δ < rh` and repayment is ever chosen. -/
theorem onset_iff (h : Front l xh) : Changes l.world.Only 1 true ↔ l.Δ < l.rh ∧ (l.cap < l.gain xh ∨ Worth l xh) := by
  rw [changes_one_iff]
  constructor
  · rintro ⟨a, b, ha, hab, h1, h2⟩
    have k1 := (h.repay_iff ha).1 h1
    have k2 := (h.default_iff (ha.trans hab.le)).1 h2
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hv := h.vf_pos
      rcases k2 with k | k
      · nlinarith [k1.1, mul_nonneg (sub_nonneg.2 hab.le) (show 0 ≤ l.cap * (l.A - l.cap) - (l.rh - l.Δ) by linarith [not_lt.1 hc])]
      · nlinarith [h.gain_pos, mul_nonneg (ha.trans hab.le) (show 0 ≤ l.Δ - l.rh by linarith [not_lt.1 hc])]
    · rcases lt_or_ge l.cap (l.gain xh) with c | c
      · exact Or.inl c
      · exact Or.inr ((h.worth_iff c).1 ⟨a, ha, h1⟩)
  · rintro ⟨hm, H⟩
    obtain ⟨a, ha, ho⟩ : ∃ a, 0 ≤ a ∧ l.world.Only a true := by
      rcases lt_or_ge l.cap (l.gain xh) with c | c
      · exact ⟨0, le_rfl, (h.repay_iff le_rfl).2 ⟨by rw [zero_mul]; linarith, by rw [zero_mul]; exact h.gain_pos⟩⟩
      · exact (h.worth_iff c).2 (H.resolve_left (not_lt.2 c))
    obtain ⟨c, h1, -, h3⟩ := h.late hm a
    exact ⟨a, c, ha, h1, ho, h3⟩

/-- **Default, repayment, default:** exactly if `gain < cap`, `Δ < rh` and `Worth`. -/
theorem double_iff (h : Front l xh) : Changes l.world.Only 2 false ↔ l.gain xh < l.cap ∧ l.Δ < l.rh ∧ Worth l xh := by
  constructor
  · intro H
    have h1 := h.reversal_iff.1 (H.mono (by norm_num))
    have h2 := h.onset_iff.1 H.tail
    exact ⟨h1.1, h2.1, h1.2⟩
  · rintro ⟨hK, hm, hw⟩
    obtain ⟨a, b, h0, h1, h2, h3⟩ := changes_one_iff.1 (h.reversal_iff.2 ⟨hK, hw⟩)
    obtain ⟨c, h4, -, h5⟩ := h.late hm b
    exact changes_two_iff.2 ⟨a, b, c, h0, h1, h4, h2, h3, h5⟩

end Front

/-- The premises hold: the example `front`, with `xh = 5/2`. -/
lemma front_front {α : ℝ} (h : 0 ≤ α) : Front (front α) (5 / 2) := by
  refine ⟨front_ok h, ?_, ?_, ?_, ?_⟩ <;> norm_num [front]

/-- In that example, with share `α` of the debt held by the sanctioning country, the sequence default, repayment, default occurs exactly for
`α < 2/11`. -/
theorem front_double {α : ℝ} (h : 0 ≤ α) : Changes (front α).world.Only 2 false ↔ α < 2 / 11 := by
  rw [(front_front h).double_iff]
  have e : (front α).gain (5 / 2) = 5 / 2 + α * (11 / 4) := by simp only [gain, front]; norm_num
  unfold Worth
  rw [e]
  simp only [front]
  constructor
  · rintro ⟨a, -, -⟩; linarith
  · intro a; exact ⟨by linarith, by norm_num, by linarith⟩

end Lin

end QR01
