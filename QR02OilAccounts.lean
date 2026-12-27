import QR02Oil

/-!
Oil accounts measured relative to embargo. Profits are evaluated at the domestic
market price on all output, so only the trading spread on exports may be added.
The sign comparison is strict on a nonempty interval in every admissible economy.
-/
noncomputable section
namespace QR02.Oil

def rent (t : Allocation) : ℝ := (t.P-t.p)*t.x
def producer (t : Allocation) : ℝ := profit t.p t.s

variable (w : QR02.Oil)

def resident (t : Allocation) : ℝ := w.domestic t.c - t.p*t.c
def sanctioner (t : Allocation) : ℝ := w.utility t.z - t.P*t.z
def treasury (t : Allocation) : ℝ := producer t + rent t - profit w.d w.d
def total (t : Allocation) : ℝ :=
  t.P*t.x + w.domestic t.c - t.s^2/2 - (w.domestic w.d - w.d^2/2)

theorem no_double_count {t : Allocation} (h : t.s = t.c + t.x) :
    w.total t = w.treasury t + w.resident t - w.resident (w.alloc 0) := by
  unfold total treasury producer profit rent resident
  rw [h]
  simp only [alloc, localPrice, zero_div, sub_zero, add_zero]
  ring

theorem producer_alloc (x : ℝ) :
    producer (w.alloc x) - profit w.d w.d = w.d*x/2+x^2/8 := by
  simp only [producer, profit, alloc, localPrice]
  ring

theorem rent_alloc (x : ℝ) :
    rent (w.alloc x) = (w.A-w.d)*x-3*x^2/2 := by
  simp only [rent, alloc, price, localPrice]
  ring

theorem resident_alloc (x : ℝ) :
    w.resident (w.alloc x) - w.resident (w.alloc 0) = -w.d*x/2+x^2/8 := by
  simp only [resident, domestic, alloc, localPrice]
  ring

theorem treasury_alloc (x : ℝ) : w.treasury (w.alloc x) = w.revenue x := by
  simp only [treasury, producer, profit, rent, alloc, price, localPrice, revenue, cost]
  ring

theorem sanctioner_alloc (x : ℝ) : w.sanctioner (w.alloc x) = w.surplus x := by
  simp only [sanctioner, utility, alloc, price, surplus]
  have ht := w.hθ
  field_simp
  ring

theorem total_alloc (x : ℝ) : w.total (w.alloc x) = w.national x := by
  simp only [total, domestic, alloc, price, localPrice, national]
  ring

theorem accounts {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) :
    w.treasury t = w.revenue t.x ∧ w.sanctioner t = w.surplus t.x ∧
    w.total t = w.national t.x := by
  rw [(w.equilibrium_iff.mp h).2]
  exact ⟨w.treasury_alloc _, w.sanctioner_alloc _, w.total_alloc _⟩

theorem reduced_accounts {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) :
    let x := min q w.xf
    w.treasury t = x*(w.A-x) - (w.d*x/2 + 3*x^2/8) ∧
      w.sanctioner t = w.θ*x^2/2 ∧ w.total t = x*(w.A-x) - (w.d*x+x^2/4) := by
  rw [(w.equilibrium_iff.mp h).2]
  exact ⟨w.treasury_alloc _, w.sanctioner_alloc _, w.total_alloc _⟩

theorem revenue_positive {x : ℝ} (hx : 0 < x) (he : x ≤ w.xf) : 0 < w.revenue x := by
  have hv : 0 < w.A - w.d/2 - 11*x/8 := by
    unfold xf at he
    linarith [w.hd, w.hA]
  unfold revenue price cost
  linarith [mul_pos hx hv]

theorem national_positive {x : ℝ} (hx : 0 < x) (he : x ≤ w.xf) : 0 < w.national x := by
  have hv : 0 < w.A - w.d - 5*x/4 := by unfold xf at he; linarith [w.hA]
  unfold national price
  linarith [mul_pos hx hv]

theorem national_lt_revenue {x : ℝ} (hx : 0 < x) (he : x ≤ w.xf) :
    w.national x < w.revenue x := by
  have hv : 0 < 4*w.d-x := by linarith [w.xf_lt, w.hd]
  unfold revenue cost national
  linarith [mul_pos hx hv]

theorem surplus_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    w.surplus x < w.surplus y := by
  have hs : x^2 < y^2 := by nlinarith
  unfold surplus
  linarith [mul_lt_mul_of_pos_left hs w.hθ]

def fiscalPeak : ℝ := (4*w.A-2*w.d)/11
def welfarePeak : ℝ := 2*(w.A-w.d)/5

theorem peaks :
    0 < w.welfarePeak ∧ w.welfarePeak < min w.fiscalPeak w.xf := by
  unfold welfarePeak fiscalPeak xf
  exact ⟨by linarith [w.hA], lt_min (by linarith [w.ht, w.hd]) (by linarith [w.hA])⟩

theorem revenue_diff (x y : ℝ) :
    w.revenue y - w.revenue x = (y-x)*(2*w.fiscalPeak-x-y)*11/8 := by
  unfold revenue cost price fiscalPeak
  ring

theorem national_diff (x y : ℝ) :
    w.national y - w.national x = (y-x)*(2*w.welfarePeak-x-y)*5/4 := by
  unfold national price welfarePeak
  ring

theorem revenue_up {x y : ℝ} (h : x < y) (hy : y ≤ w.fiscalPeak) :
    w.revenue x < w.revenue y := by
  have hx : 0 < y-x := by linarith
  have hp : 0 < 2*w.fiscalPeak-x-y := by linarith
  apply sub_pos.mp
  rw [w.revenue_diff]
  positivity

theorem revenue_down {x y : ℝ} (h : x < y) (hx : w.fiscalPeak ≤ x) :
    w.revenue y < w.revenue x := by
  have hy : 0 < y-x := by linarith
  have hp : 2*w.fiscalPeak-x-y < 0 := by linarith
  linarith [w.revenue_diff x y, mul_neg_of_pos_of_neg hy hp]

theorem national_up {x y : ℝ} (h : x < y) (hy : y ≤ w.welfarePeak) :
    w.national x < w.national y := by
  have hx : 0 < y-x := by linarith
  have hp : 0 < 2*w.welfarePeak-x-y := by linarith
  apply sub_pos.mp
  rw [w.national_diff]
  positivity

theorem national_down {x y : ℝ} (h : x < y) (hx : w.welfarePeak ≤ x) :
    w.national y < w.national x := by
  have hy : 0 < y-x := by linarith
  have hp : 2*w.welfarePeak-x-y < 0 := by linarith
  linarith [w.national_diff x y, mul_neg_of_pos_of_neg hy hp]

theorem revenue_strict_iff :
    StrictMonoOn w.revenue (Set.Icc 0 w.xf) ↔ 5*w.A ≤ 8*w.d := by
  constructor
  · intro h
    by_contra! ha
    have hp : w.fiscalPeak < w.xf := by unfold fiscalPeak xf; linarith
    have hp0 := w.peaks.1.trans (lt_of_lt_of_le w.peaks.2 (min_le_left _ _))
    exact (w.revenue_down hp le_rfl).not_ge (h ⟨hp0.le,hp.le⟩ ⟨w.xf_pos.le,le_rfl⟩ hp).le
  · intro h _ _ y hy hxy
    have hp : w.xf ≤ w.fiscalPeak := by unfold fiscalPeak xf; linarith
    exact w.revenue_up hxy (hy.2.trans hp)

theorem interval_divergence {x y : ℝ} (hx : w.welfarePeak ≤ x) (h : x < y)
    (hy : y ≤ min w.fiscalPeak w.xf) :
    w.Equilibrium x (w.alloc x) ∧ w.Equilibrium y (w.alloc y) ∧
      w.treasury (w.alloc x) < w.treasury (w.alloc y) ∧
      w.total (w.alloc y) < w.total (w.alloc x) ∧
      w.sanctioner (w.alloc x) < w.sanctioner (w.alloc y) := by
  have hx0 := w.peaks.1.le.trans hx
  have hy0 := hx0.trans h.le
  have hye := hy.trans (min_le_right _ _)
  rw [w.treasury_alloc, w.treasury_alloc, w.total_alloc, w.total_alloc,
    w.sanctioner_alloc, w.sanctioner_alloc]
  exact ⟨w.alloc_equilibrium hx0 (h.le.trans hye) le_rfl (.inl rfl),
    w.alloc_equilibrium hy0 hye le_rfl (.inl rfl),
    w.revenue_up h (hy.trans (min_le_left _ _)), w.national_down h hx,
    w.surplus_strict hx0 h⟩

theorem opposite_effects :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y ≤ w.xf ∧
      w.Equilibrium x (w.alloc x) ∧ w.Equilibrium y (w.alloc y) ∧
      w.treasury (w.alloc x) < w.treasury (w.alloc y) ∧
      w.total (w.alloc y) < w.total (w.alloc x) ∧
      w.sanctioner (w.alloc x) < w.sanctioner (w.alloc y) :=
  ⟨_, _, w.peaks.1, w.peaks.2, min_le_right _ _, w.interval_divergence le_rfl w.peaks.2 le_rfl⟩

end QR02.Oil
