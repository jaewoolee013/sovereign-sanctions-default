import QR01Pivot

/-!
# Q-R01, counting changes, and the bound for well-behaved demand

`Changes n r`: there are `n + 1` increasing weights at which the outcome is unique and alternates, starting
with `r`. If net revenue is concave in the quantity, the oil surplus convex (both hold for linear
residual demand and convex cost) and damage affine, there are at most three changes, for every debtor.
-/

open Set

namespace QR01

/-- The outcome changes at least `n` times as the weight rises, starting with `r`. -/
def Changes (O : ℝ → Bool → Prop) (n : ℕ) (r : Bool) : Prop :=
  ∃ η : ℕ → ℝ, (∀ i j, i < j → j ≤ n → η i < η j) ∧ 0 ≤ η 0 ∧
    ∀ i ≤ n, O (η i) (if Even i then r else !r)

lemma Changes.mono {O : ℝ → Bool → Prop} {n m : ℕ} {r : Bool} (h : Changes O n r) (hm : m ≤ n) : Changes O m r := by
  obtain ⟨η, a, b, c⟩ := h
  exact ⟨η, fun i j hij hj => a i j hij (hj.trans hm), b, fun i hi => c i (hi.trans hm)⟩

lemma Changes.tail {O : ℝ → Bool → Prop} {n : ℕ} {r : Bool} (h : Changes O (n + 1) r) : Changes O n (!r) := by
  obtain ⟨η, a, b, c⟩ := h
  refine ⟨fun i => η (i + 1), fun i j hij hj => a _ _ (by omega) (by omega), b.trans (a 0 1 (by omega) (by omega)).le, fun i hi => ?_⟩
  have := c (i + 1) (by omega)
  rcases Nat.even_or_odd i with e | e
  · rw [ite_eq_right (by rw [Nat.not_even_iff_odd]; exact e.add_one)] at this
    rwa [ite_eq_left e]
  · rw [ite_eq_left e.add_one] at this
    rw [ite_eq_right (Nat.not_even_iff_odd.2 e), Bool.not_not]; exact this

namespace Game

variable {g : Game}

/-- One play that is optimal at two weights is optimal in between. -/
lemma opt_between {x : ℝ} {r : Bool} {a b t : ℝ} (ha : g.Opt a x r) (hb : g.Opt b x r) (h1 : a ≤ t) (h2 : t ≤ b) :
    g.Opt t x r := by
  refine ⟨ha.1, fun x' r' hx' => ?_⟩
  have c1 := ha.2 _ _ hx'
  have c2 := hb.2 _ _ hx'
  unfold pay at c1 c2 ⊢
  rcases le_total (g.harm x r) (g.harm x' r') with hh | hh
  · nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hh)]
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hh)]

/-- Well-behaved market: concave net revenue and convex oil surplus. -/
structure Shape (g : Game) : Prop where
  ρ_conc : ConcaveOn ℝ (Icc 0 g.x0) g.ρ
  S_conv : ConvexOn ℝ (Icc 0 g.x0) g.S

/-- With concave revenue and a debtor that takes the costly decision `r` without sanctions, the quantities at
which `r` is optimal are an upper interval and those at which the other decision is optimal a lower one. -/
lemma sets_are_intervals (h : g.Regular) (hs : g.Shape) {r : Bool} (hr : g.D.now (!r) < g.D.now r)
    (h0 : ¬ g.D.Best (!r) (g.res g.x0)) :
    (∀ x y, g.Adm x r → x ≤ y → y ≤ g.x0 → g.Adm y r) ∧ (∀ x y, g.Adm y (!r) → 0 ≤ x → x ≤ y → g.Adm x (!r)) := by
  have hb0 : g.D.Best r (g.res g.x0) := by
    have := adm_other h (r := !r) (mem_x0 h) h0
    rw [Bool.not_not] at this; exact this.2
  -- a later quantity with the other decision has revenue no smaller than an earlier one
  have key : ∀ x y, 0 ≤ x → x ≤ y → y ≤ g.x0 → g.D.Best (!r) (g.res y) → g.res x ≤ g.res y := by
    intro x y hx hxy hy hb
    by_contra hc
    have hlt : g.ρ y < g.ρ x := by unfold res at hc; linarith [not_le.1 hc]
    have hy0 : g.res y < g.res g.x0 := by
      by_contra hc'
      rcases (not_lt.1 hc').eq_or_lt with e | e
      · exact h0 (by rw [e]; exact hb)
      · exact (Debtor.best_strict h.debtor hr hb0 e).2 hb
    have := hs.ρ_conc.min_le_of_mem_Icc ⟨hx, hxy.trans hy⟩ (mem_x0 h) ⟨hxy, hy⟩
    unfold res at hy0
    rcases min_choice (g.ρ x) (g.ρ g.x0) with e | e <;> rw [e] at this <;> linarith
  constructor
  · intro x y hx hxy hy
    have hy' : y ∈ Icc 0 g.x0 := ⟨hx.1.1.trans hxy, hy⟩
    refine ⟨hy', ?_⟩
    by_contra hn
    have hb := (adm_other h hy' hn).2
    exact hn (Debtor.best_up h.debtor hr hx.2 (key x y hx.1.1 hxy hy hb))
  · intro x y hy hx hxy
    have hx' : x ∈ Icc 0 g.x0 := ⟨hx, hxy.trans hy.1.2⟩
    refine ⟨hx', ?_⟩
    have hle := key x y hx hxy hy.1.2 hy.2
    rcases hle.eq_or_lt with e | e
    · rw [e]; exact hy.2
    · by_contra hn
      have := adm_other h (r := !r) hx' hn
      rw [Bool.not_not] at this
      exact (Debtor.best_strict h.debtor hr this.2 e).2 hy.2

/-- **Upper bounds in terms of the number of changes.** `r` is the decision that costs more at date 0. -/
theorem changes_interval (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0)) :
    ¬ Changes g.Only 2 r ∧ ¬ Changes g.Only 3 (!r) := by
  have H : ¬ Changes g.Only 2 r := by
    rintro ⟨η, hm, h00, ho⟩
    have o0 := (ho 0 (by omega)).1
    have o1 := (ho 1 (by omega)).2
    have o2 := (ho 2 (by omega)).1
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide), Bool.not_not] at o1
    exact o1 (interval h hr h0 (hm 0 1 (by omega) (by omega)).le (hm 1 2 (by omega) (by omega)).le o0 o2 h00)
  refine ⟨H, fun h3 => H ?_⟩
  have := h3.tail
  rwa [Bool.not_not] at this

theorem changes_no_return (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : g.D.Best r (g.res g.x0))
    (hL : g.claim (!r) ≤ g.claim r) : ¬ Changes g.Only 1 (!r) ∧ ¬ Changes g.Only 2 r := by
  have H : ¬ Changes g.Only 1 (!r) := by
    rintro ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := (ho 1 (by omega)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide), Bool.not_not] at o1
    have := o0.2
    rw [Bool.not_not] at this
    exact this (no_return h hr h0 hL h00 (hm 0 1 (by omega) (by omega)) o0.1 o1)
  exact ⟨H, fun h2 => H h2.tail⟩

/-- No change from default to repayment, hence at most one change. -/
lemma changes_of_no_return (H : ∀ η₁ η₂, 0 ≤ η₁ → η₁ < η₂ → g.Out η₁ false → g.Out η₂ true → g.Out η₁ true) :
    ¬ Changes g.Only 1 false ∧ ¬ Changes g.Only 2 true := by
  have H1 : ¬ Changes g.Only 1 false := by
    rintro ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := (ho 1 (by omega)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    exact o0.2 (H _ _ h00 (hm 0 1 (by omega) (by omega)) o0.1 o1)
  exact ⟨H1, fun h2 => H1 h2.tail⟩

end Game

end QR01
