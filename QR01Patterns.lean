import QR01Linear

/-!
# Q-R01, every pattern with linear demand

`D` stands for default, `R` for repayment, in the order in which they occur as the weight `η` rises.
-/

open Set

namespace QR01

namespace Lin

/-- Payment due exceeds the date 0 cost of default by 2; the debtor repays when oil revenue is at least `15/4`.
Residual demand is `4 - p`, the free quantity is `3`. The share of the debt held is `α`. -/
noncomputable def front (α : ℝ) : Lin := ⟨4, 3, 1 / 4, 2, 1 / 4, 15 / 4, 1, 1 / 8, α⟩

lemma front_ok {α : ℝ} (h : 0 ≤ α) : (front α).Ok := by
  constructor <;> norm_num [front]
  exact h

/-- **D, R, D.** With one eleventh of the debt held, default is the only outcome for `η < 1/5`, repayment for
`1/5 < η < 11/7`, and default again for `η > 11/7`. -/
theorem pattern_DRD : (front (1 / 11)).world.Regular 1 3 1 ∧
    (∀ η, 0 ≤ η → η < 1 / 5 → (front (1 / 11)).world.Only η false) ∧
    (∀ η, 1 / 5 < η → η < 11 / 7 → (front (1 / 11)).world.Only η true) ∧
    (∀ η, 11 / 7 < η → (front (1 / 11)).world.Only η false) := by
  have ok := front_ok (α := 1 / 11) (by norm_num)
  have reg := world_regular ok
  rw [show (front (1 / 11)).A - (front (1 / 11)).cap = 1 by norm_num [front]] at reg
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, front, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
  · refine only_of ok (xs := 5 / 2) ⟨by norm_num, by norm_num [front]⟩ (by norm_num [front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, front, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
    · -- default outcomes: the payoff is convex in the quantity, so compare with the ends 0 and 3
      nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [front]⟩ (by norm_num [front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, front, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith

/-- **R, D.** The same economy when the whole debt is held in the sanctioning country: one change, at `η = 3`. -/
theorem pattern_RD : (front 1).world.Regular 1 3 1 ∧
    (∀ η, 0 ≤ η → η < 3 → (front 1).world.Only η true) ∧ (∀ η, 3 < η → (front 1).world.Only η false) := by
  have ok := front_ok (α := 1) (by norm_num)
  have reg := world_regular ok
  rw [show (front 1).A - (front 1).cap = 1 by norm_num [front]] at reg
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 5 / 2) ⟨by norm_num, by norm_num [front]⟩ (by norm_num [front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, front, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
    · nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [front]⟩ (by norm_num [front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, front, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith

/-- As `front`, with a payment that exceeds the date 0 cost of default by 4. -/
noncomputable def heavy : Lin := ⟨4, 3, 1 / 4, 4, 5 / 4, 15 / 4, 1, 1 / 2, 1 / 19⟩

lemma heavy_ok : heavy.Ok := by constructor <;> norm_num [heavy]

/-- **D, R.** One change, from default to repayment, at `η = 1/13`; the debtor passes the embargo test. -/
theorem pattern_DR : heavy.world.Regular 1 3 1 ∧
    (∀ η, 0 ≤ η → η < 1 / 13 → heavy.world.Only η false) ∧ (∀ η, 1 / 13 < η → heavy.world.Only η true) := by
  have ok := heavy_ok
  have reg := world_regular ok
  rw [show heavy.A - heavy.cap = 1 by norm_num [heavy]] at reg
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [heavy]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, heavy, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
  · refine only_of ok (xs := 5 / 2) ⟨by norm_num, by norm_num [heavy]⟩ (by norm_num [heavy]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, heavy, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
    · nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]

/-- Default costs more than the payment due by 2; the debtor repays when oil revenue is at most `15/4`. -/
noncomputable def back : Lin := ⟨4, 3, 9 / 4, -2, 1 / 4, 15 / 4, 3 / 2, 1 / 8, 1 / 4⟩

lemma back_ok : back.Ok := by constructor <;> norm_num [back]

/-- **R, D, R.** The debtor repays without sanctions. Default is the only outcome for `3/5 < η < 9/7`, and
repayment the only outcome for smaller and for larger weights. -/
theorem pattern_RDR : back.world.Regular 1 3 1 ∧
    (∀ η, 0 ≤ η → η < 3 / 5 → back.world.Only η true) ∧ (∀ η, 3 / 5 < η → η < 9 / 7 → back.world.Only η false) ∧
    (∀ η, 9 / 7 < η → back.world.Only η true) := by
  have ok := back_ok
  have reg := world_regular ok
  rw [show back.A - back.cap = 1 by norm_num [back]] at reg
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [back]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, back, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
  · refine only_of ok (xs := 5 / 2) ⟨by norm_num, by norm_num [back]⟩ (by norm_num [back]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, back, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
    · nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg a (sub_nonneg.2 b)), mul_nonneg a (sub_nonneg.2 b)]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [back]⟩ (by norm_num [back]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [linPay, back, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith

/-- Default costs more than the payment due by 28; the debtor repays when oil revenue is at most 27. Residual
demand is `12 - p`; the free quantity 6 also maximises revenue. -/
noncomputable def back3 : Lin := ⟨12, 6, 29, -28, 1, 27, 15, 1 / 2, 8 / 17⟩

lemma back3_ok : back3.Ok := by constructor <;> norm_num [back3]

/-- **R, D, R, D.** Three changes with linear demand, at `η = 1/19`, `1/4` and `1`. The debtor defaults without
sanctions. The bound of `three_changes` is attained. -/
theorem pattern_RDRD : back3.world.Regular 6 6 1 ∧
    (∀ η, 0 ≤ η → η < 1 / 19 → back3.world.Only η true) ∧ (∀ η, 1 / 19 < η → η < 1 / 4 → back3.world.Only η false) ∧
    (∀ η, 1 / 4 < η → η < 1 → back3.world.Only η true) ∧ (∀ η, 1 < η → back3.world.Only η false) := by
  have ok := back3_ok
  have reg := world_regular ok
  rw [show back3.A - back3.cap = 6 by norm_num [back3]] at reg
  have low : ∀ {x : ℝ}, x ≤ 6 → x * (12 - x) ≤ 27 → x ≤ 3 := fun {x} h1 h2 => by nlinarith
  have high : ∀ {x : ℝ}, x ≤ 6 → 27 ≤ x * (12 - x) → 3 ≤ x := fun {x} h1 h2 => by nlinarith
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 3) ⟨by norm_num, by norm_num [back3]⟩ (by norm_num [back3]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back3, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := low b (by linarith)
      nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 c)), mul_nonneg a (sub_nonneg.2 c)]
    · have c := high b (by linarith)
      nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)), mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)]
  · refine only_of ok (xs := 6) ⟨by norm_num, le_rfl⟩ (by norm_num [back3]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back3, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := high b (by linarith)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)), mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)]
    · have c := low b (by linarith)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg a (sub_nonneg.2 c)), mul_nonneg a (sub_nonneg.2 c)]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [back3]⟩ (by norm_num [back3]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back3, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := low b (by linarith)
      nlinarith [mul_nonneg a (sub_nonneg.2 c)]
    · have c := high b (by linarith)
      have d1 : 0 < 1 - η := by linarith
      have d2 : 0 < 4 * η - 1 := by linarith
      nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)),
        mul_nonneg (sub_nonneg.2 b) d1.le, mul_nonneg (sub_nonneg.2 c) d2.le]
  · refine only_of ok (xs := 3) ⟨by norm_num, by norm_num [back3]⟩ (by norm_num [back3]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back3, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := high b (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)]
    · have c := low b (by linarith)
      nlinarith [mul_nonneg a (sub_nonneg.2 c)]

/-- As `front`, but the capacity of the exporter is 2, where revenue is highest, so that the debtor repays
without sanctions. -/
noncomputable def mid : Lin := ⟨4, 2, 1 / 4, 2, 1 / 4, 15 / 4, 1, 1 / 8, 1 / 11⟩

lemma mid_ok : mid.Ok := by constructor <;> norm_num [mid]

/-- **R, D, from repayment without sanctions.** One change at `η = 9/8`. The optimal limit jumps from no
restriction to a full embargo. -/
theorem pattern_mid : mid.world.Regular 2 2 1 ∧
    (∀ η, 0 ≤ η → η < 9 / 8 → mid.world.Only η true) ∧ (∀ η, 9 / 8 < η → mid.world.Only η false) := by
  have ok := mid_ok
  have reg := world_regular ok
  rw [show mid.A - mid.cap = 2 by norm_num [mid]] at reg
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 2) ⟨by norm_num, by norm_num [mid]⟩ (by norm_num [mid]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 2 at b <;>
      simp only [linPay, mid, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : 3 / 2 ≤ x := by nlinarith
      nlinarith [mul_nonneg h0 (sq_nonneg (2 - x)), mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 b),
        mul_nonneg h0 (mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 b)), mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 b)]
    · have : x ≤ 3 / 2 := by nlinarith
      nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 this)), mul_nonneg a (sub_nonneg.2 this),
        mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 this), mul_nonneg (sub_nonneg.2 h1.le) a]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [mid]⟩ (by norm_num [mid]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 2 at b <;>
      simp only [linPay, mid, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · have : 3 / 2 ≤ x := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 this)]

/-- As `back3`, with the point of indifference at revenue 11 and default costlier than the payment by 15. -/
noncomputable def back2 : Lin := ⟨12, 6, 16, -15, 1, 11, 15, 1 / 2, 8 / 17⟩

lemma back2_ok : back2.Ok := by constructor <;> norm_num [back2]

/-- **D, R, D although a rich debtor defaults.** Two changes at `η = 2/21` and `η = 3/4`. The debtor defaults without
sanctions; repayment is brought about by a full embargo, and default again by a mild supply of oil. -/
theorem pattern_DRD_back : back2.world.Regular 6 6 1 ∧
    (∀ η, 0 ≤ η → η < 2 / 21 → back2.world.Only η false) ∧ (∀ η, 2 / 21 < η → η < 3 / 4 → back2.world.Only η true) ∧
    (∀ η, 3 / 4 < η → back2.world.Only η false) := by
  have ok := back2_ok
  have reg := world_regular ok
  rw [show back2.A - back2.cap = 6 by norm_num [back2]] at reg
  have low : ∀ {x : ℝ}, x ≤ 6 → x * (12 - x) ≤ 11 → x ≤ 1 := fun {x} h1 h2 => by nlinarith
  have high : ∀ {x : ℝ}, x ≤ 6 → 11 ≤ x * (12 - x) → 1 ≤ x := fun {x} h1 h2 => by nlinarith
  refine ⟨reg, fun η h0 h1 => ?_, fun η h0 h1 => ?_, fun η h0 => ?_⟩
  · refine only_of ok (xs := 6) ⟨by norm_num, le_rfl⟩ (by norm_num [back2]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back2, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := high b (by linarith)
      nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)), mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)]
    · have c := low b (by linarith)
      nlinarith [mul_nonneg h0 (mul_nonneg a (sub_nonneg.2 c)), mul_nonneg a (sub_nonneg.2 c)]
  · refine only_of ok (xs := 0) ⟨le_rfl, by norm_num [back2]⟩ (by norm_num [back2]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := low b (by linarith)
      nlinarith [mul_nonneg a (sub_nonneg.2 c)]
    · have c := high b (by linarith)
      have d1 : 0 < 3 / 4 - η := by linarith
      have d2 : 0 < 21 * η - 2 := by linarith
      nlinarith [mul_nonneg (show (0:ℝ) ≤ η by linarith) (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)),
        mul_nonneg (sub_nonneg.2 b) d1.le, mul_nonneg (sub_nonneg.2 c) d2.le]
  · refine only_of ok (xs := 1) ⟨by norm_num, by norm_num [back2]⟩ (by norm_num [back2]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 6 at b <;>
      simp only [linPay, back2, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have c := high b (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 b)]
    · have c := low b (by linarith)
      nlinarith [mul_nonneg a (sub_nonneg.2 c)]

end Lin

end QR01
