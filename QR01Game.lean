import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Q-R01, the debtor's choice and the sanctioning country's problem

Two dates. The war is at date 0. The debtor owes `κ` at date 0 and `B` at date 1. If it defaults it
bears the costs `φ0` at date 0 and `φ1` at date 1 instead. Net oil revenue at date 0 is common to both
branches. The sanctioning country moves first and picks the quantity `x` that is exported.
-/

open Set

namespace QR01

/-- The indebted oil exporter. `fl` is the least amount of resources it must have at date 0. -/
structure Debtor where
  y0 : ℝ
  y1 : ℝ
  κ : ℝ
  B : ℝ
  φ0 : ℝ
  φ1 : ℝ
  β : ℝ
  fl : ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ

namespace Debtor

variable (D : Debtor)

/-- What the decision costs at date 0; `true` means repay, `false` means default. -/
def now (r : Bool) : ℝ := if r then D.κ else D.φ0

/-- What the decision costs at date 1. -/
def later (r : Bool) : ℝ := if r then D.B else D.φ1

/-- Resources that remain for the war period when gross resources are `m`. -/
def war (r : Bool) (m : ℝ) : ℝ := m - D.now r

/-- Lifetime utility of the decision `r`. -/
noncomputable def value (r : Bool) (m : ℝ) : ℝ := D.U (D.war r m) + D.β * D.V (D.y1 - D.later r)

/-- The decision can be paid for at date 0. -/
def Feasible (r : Bool) (m : ℝ) : Prop := D.fl ≤ D.war r m

/-- `r` is an optimal decision with gross resources `m`. At a tie both decisions are optimal. -/
def Best (r : Bool) (m : ℝ) : Prop :=
  D.Feasible r m ∧ (D.Feasible (!r) m → D.value (!r) m ≤ D.value r m)

/-- Standing assumptions. Default is always affordable. -/
structure Regular : Prop where
  β_pos : 0 < D.β
  concave : StrictConcaveOn ℝ (Ici D.fl) D.U
  mono : StrictMonoOn D.U (Ici D.fl)
  cont : ContinuousOn D.U (Ici D.fl)
  mono1 : StrictMono D.V
  floor : D.fl ≤ D.y0 - D.φ0

variable {D}

lemma best_or (m : ℝ) (h : D.Feasible true m ∨ D.Feasible false m) : D.Best true m ∨ D.Best false m := by
  unfold Best
  by_cases ht : D.Feasible true m <;> by_cases hf : D.Feasible false m
  · rcases le_total (D.value false m) (D.value true m) with h1 | h1
    · exact Or.inl ⟨ht, fun _ => h1⟩
    · exact Or.inr ⟨hf, fun _ => h1⟩
  · exact Or.inl ⟨ht, fun h1 => absurd h1 hf⟩
  · exact Or.inr ⟨hf, fun h1 => absurd h1 ht⟩
  · exact absurd h (by tauto)

/-- Increments of a strictly concave function fall. -/
lemma increment_lt {f : ℝ → ℝ} {fl a b d : ℝ} (hf : StrictConcaveOn ℝ (Ici fl) f) (ha : fl ≤ a) (hab : a < b)
    (hd : 0 < d) : f (b + d) - f b < f (a + d) - f a := by
  have h1 := hf.slope_anti_adjacent (x := a) (y := a + d) (z := b + d) ha (by simp only [mem_Ici]; linarith)
    (by linarith) (by linarith)
  have h2 := hf.slope_anti_adjacent (x := a) (y := b) (z := b + d) ha (by simp only [mem_Ici]; linarith)
    hab (by linarith)
  have e1 : b + d - (a + d) = b - a := by ring
  have e2 : a + d - a = d := by ring
  have e3 : b + d - b = d := by ring
  rw [e1, e2, div_lt_div_iff₀ (by linarith) hd] at h1
  rw [e3, div_lt_div_iff₀ hd (by linarith)] at h2
  have hba : 0 < b - a := by linarith
  -- (f (b+d) - f (a+d)) * d < (f (a+d) - f a) * (b-a) and (f (b+d) - f b) * (b-a) < (f b - f a) * d
  have : (f (b + d) - f b) * (b - a) < (f (a + d) - f a) * (b - a) := by nlinarith
  exact lt_of_mul_lt_mul_right this hba.le

/-- **The decision that costs more now is the one a rich debtor takes.** If `r` costs more at date 0
than the alternative and is optimal with resources `m`, it is the only optimal decision with more. -/
lemma best_strict (hD : D.Regular) {r : Bool} (hr : D.now (!r) < D.now r) {m m' : ℝ} (h : D.Best r m) (hm : m < m') :
    D.Best r m' ∧ ¬ D.Best (!r) m' := by
  obtain ⟨h1, h2⟩ := h
  have f0 : D.Feasible (!r) m := by unfold Feasible war at *; linarith
  have f1 : D.Feasible r m' := by unfold Feasible war at *; linarith
  have key : D.value (!r) m' < D.value r m' := by
    have h3 := h2 f0
    have h4 := increment_lt (d := D.now r - D.now (!r)) hD.concave h1 (b := m' - D.now r)
      (by unfold war; linarith) (by linarith)
    unfold value war at *
    have e1 : m' - D.now r + (D.now r - D.now (!r)) = m' - D.now (!r) := by ring
    have e2 : m - D.now r + (D.now r - D.now (!r)) = m - D.now (!r) := by ring
    rw [e1, e2] at h4
    linarith
  refine ⟨⟨f1, fun _ => key.le⟩, fun h5 => ?_⟩
  have := h5.2 (by rwa [Bool.not_not])
  rw [Bool.not_not] at this
  exact absurd key (not_lt.2 this)

lemma best_up (hD : D.Regular) {r : Bool} (hr : D.now (!r) < D.now r) {m m' : ℝ} (h : D.Best r m) (hm : m ≤ m') :
    D.Best r m' := by
  rcases hm.eq_or_lt with rfl | hm
  · exact h
  · exact (best_strict hD hr h hm).1

/-- If one decision is cheaper at both dates, it is the only optimal one, whatever the revenue. -/
lemma best_cheaper (hD : D.Regular) {r : Bool} (h0 : D.now r ≤ D.now (!r)) (h1 : D.later r ≤ D.later (!r))
    (hs : D.now r < D.now (!r) ∨ D.later r < D.later (!r)) {m : ℝ} (hf : D.Feasible r m) :
    D.Best r m ∧ ¬ D.Best (!r) m := by
  have key : D.Feasible (!r) m → D.value (!r) m < D.value r m := by
    intro hf'
    have a1 : D.U (D.war (!r) m) ≤ D.U (D.war r m) :=
      hD.mono.monotoneOn hf' hf (by unfold war; linarith)
    have a2 : D.V (D.y1 - D.later (!r)) ≤ D.V (D.y1 - D.later r) := hD.mono1.monotone (by linarith)
    unfold value
    rcases hs with h | h
    · have : D.U (D.war (!r) m) < D.U (D.war r m) := hD.mono hf' hf (by unfold war; linarith)
      nlinarith [hD.β_pos, mul_le_mul_of_nonneg_left a2 hD.β_pos.le]
    · have : D.V (D.y1 - D.later (!r)) < D.V (D.y1 - D.later r) := hD.mono1 (by linarith)
      nlinarith [hD.β_pos, mul_lt_mul_of_pos_left this hD.β_pos]
  refine ⟨⟨hf, fun h => (key h).le⟩, fun h => ?_⟩
  have := h.2 (by rwa [Bool.not_not])
  rw [Bool.not_not] at this
  exact absurd (key h.1) (not_lt.2 this)

/-- **Control: linear utility.** Revenue cancels. Among resource levels at which both decisions are
affordable, the optimal decision does not depend on revenue. -/
lemma best_linear {a b : ℝ} (hU : ∀ c, D.U c = a + b * c) {r : Bool} {m m' : ℝ}
    (hm' : D.Feasible r m') (hm : D.Feasible (!r) m) (h : D.Best r m) : D.Best r m' := by
  refine ⟨hm', fun _ => ?_⟩
  have := h.2 hm
  unfold value war at *
  rw [hU, hU] at *
  linarith

end Debtor

/-- The reduced game. `x0` is the quantity exported without sanctions, `ρ x` net oil revenue and
`S x` the oil surplus of the sanctioning country when `x` is exported. `G` turns the resources of the
debtor in the war period into war damage, `L` is the value of the claims that repayment honours. -/
structure Game where
  x0 : ℝ
  ρ : ℝ → ℝ
  S : ℝ → ℝ
  D : Debtor
  G : ℝ → ℝ
  L : ℝ

namespace Game

variable (g : Game)

/-- Gross resources of the debtor at date 0. -/
def res (x : ℝ) : ℝ := g.D.y0 + g.ρ x

/-- Outcomes the sanctioning country can bring about: a quantity up to `x0` and an optimal reply. -/
def Adm (x : ℝ) (r : Bool) : Prop := x ∈ Icc 0 g.x0 ∧ g.D.Best r (g.res x)

def harm (x : ℝ) (r : Bool) : ℝ := g.G (g.D.war r (g.res x))

def claim (r : Bool) : ℝ := if r then g.L else 0

/-- Payoff of the sanctioning country: oil surplus, debt service received, war damage weighted by `η`. -/
def pay (η x : ℝ) (r : Bool) : ℝ := g.S x + g.claim r - η * g.harm x r

/-- `(x, r)` is a best outcome for the sanctioning country among all quantities and optimal replies. -/
def Opt (η x : ℝ) (r : Bool) : Prop := g.Adm x r ∧ ∀ x' r', g.Adm x' r' → g.pay η x' r' ≤ g.pay η x r

/-- Some globally optimal sanction leads to `r`. -/
def Out (η : ℝ) (r : Bool) : Prop := ∃ x, g.Opt η x r

/-- Every globally optimal sanction leads to `r`, and there is one. -/
def Only (η : ℝ) (r : Bool) : Prop := g.Out η r ∧ ¬ g.Out η (!r)

/-- Standing assumptions on the reduced game. -/
structure Regular : Prop where
  debtor : g.D.Regular
  x0_nonneg : 0 ≤ g.x0
  ρ_cont : ContinuousOn g.ρ (Icc 0 g.x0)
  ρ_nonneg : ∀ x ∈ Icc 0 g.x0, 0 ≤ g.ρ x
  S_mono : MonotoneOn g.S (Icc 0 g.x0)
  G_mono : Monotone g.G
  L_nonneg : 0 ≤ g.L

variable {g}

lemma mem_x0 (h : g.Regular) : g.x0 ∈ Icc 0 g.x0 := ⟨h.x0_nonneg, le_rfl⟩

lemma feasible_default (h : g.Regular) {x : ℝ} (hx : x ∈ Icc 0 g.x0) : g.D.Feasible false (g.res x) := by
  have := h.debtor.floor
  have := h.ρ_nonneg x hx
  unfold Debtor.Feasible Debtor.war Debtor.now res
  simp only [Bool.false_eq_true, ite_false]
  linarith

/-- **War damage never rises with the weight on it**, whatever happens to the debt. -/
theorem harm_antitone {η η' x x' : ℝ} {r r' : Bool} (hη : η < η') (h : g.Opt η x r) (h' : g.Opt η' x' r') :
    g.harm x' r' ≤ g.harm x r := by
  have h1 := h.2 _ _ h'.1
  have h2 := h'.2 _ _ h.1
  unfold pay at h1 h2
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hη) (sub_pos.2 (not_le.1 hc))]

/-- On the way from `x` to `x0` net revenue takes every value in between. -/
lemma exists_quantity (h : g.Regular) {x m : ℝ} (hx : x ∈ Icc 0 g.x0) (hm : m ∈ uIcc (g.res x) (g.res g.x0)) :
    ∃ z ∈ Icc x g.x0, g.res z = m := by
  have hc : ContinuousOn g.res (uIcc x g.x0) := by
    rw [uIcc_of_le hx.2]
    exact continuousOn_const.add (h.ρ_cont.mono (Icc_subset_Icc_left hx.1))
  obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc hc hm
  rw [uIcc_of_le hx.2] at hz
  exact ⟨z, hz, rfl⟩

lemma war_mono {r : Bool} {m m' : ℝ} (h : m ≤ m') : g.D.war r m ≤ g.D.war r m' := by
  unfold Debtor.war; linarith

/-- **Interval property.** Let `r` be the decision that costs more at date 0, and suppose that without
sanctions the debtor does not take it. Then the weights at which `r` is an optimal outcome form an
interval: the outcome can enter `r` once and leave it once. -/
theorem interval (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0))
    {η₁ η₂ η₃ : ℝ} (h12 : η₁ ≤ η₂) (h23 : η₂ ≤ η₃) (o1 : g.Out η₁ r) (o3 : g.Out η₃ r) (hη : 0 ≤ η₁) :
    g.Out η₂ r := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x3, a3, b3⟩ := o3
  have low : ∀ {x}, g.Adm x r → g.res g.x0 ≤ g.res x := fun {x} hx => by
    by_contra hc
    exact h0 (Debtor.best_up h.debtor hr hx.2 (not_le.1 hc).le)
  -- the outcome with the smaller of the two revenues, reached at the largest quantity
  obtain ⟨m, hm⟩ : ∃ m, m = min (g.res x1) (g.res x3) := ⟨_, rfl⟩
  have hbest : g.D.Best r m := by
    rcases min_choice (g.res x1) (g.res x3) with e | e <;> rw [hm, e]
    exacts [a1.2, a3.2]
  have hmax : max x1 x3 ∈ Icc 0 g.x0 := by
    rcases max_choice x1 x3 with e | e <;> rw [e]
    exacts [a1.1, a3.1]
  have hm0 : g.res g.x0 ≤ m := by rw [hm]; exact le_min (low a1) (low a3)
  have hm1 : m ≤ g.res (max x1 x3) := by
    rcases max_choice x1 x3 with e | e <;> rw [e, hm]
    exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨z, hz, ez⟩ := exists_quantity h hmax (m := m) (by rw [uIcc_of_ge (hm0.trans hm1)]; exact ⟨hm0, hm1⟩)
  have hz' : z ∈ Icc 0 g.x0 := ⟨hmax.1.trans hz.1, hz.2⟩
  have hadm : g.Adm z r := ⟨hz', by rw [ez]; exact hbest⟩
  have better : ∀ x, g.Adm x r → x ≤ z → m ≤ g.res x → ∀ η, 0 ≤ η → g.pay η x r ≤ g.pay η z r := by
    intro x hx hxz hmx η hη
    have s := h.S_mono hx.1 hz' hxz
    have w : g.harm z r ≤ g.harm x r := h.G_mono (by rw [ez]; exact war_mono hmx)
    unfold pay
    nlinarith [mul_le_mul_of_nonneg_left w hη]
  refine ⟨z, hadm, fun x' r' hx' => ?_⟩
  have c1 := (b1 _ _ hx').trans (better x1 a1 ((le_max_left _ _).trans hz.1) (by rw [hm]; exact min_le_left _ _) η₁ hη)
  have c3 := (b3 _ _ hx').trans (better x3 a3 ((le_max_right _ _).trans hz.1) (by rw [hm]; exact min_le_right _ _)
    η₃ (hη.trans (h12.trans h23)))
  unfold pay at c1 c3 ⊢
  -- the difference is affine in the weight
  rcases le_total (g.harm z r) (g.harm x' r') with hh | hh
  · nlinarith [mul_le_mul_of_nonneg_right h12 (sub_nonneg.2 hh)]
  · nlinarith [mul_le_mul_of_nonneg_right h23 (sub_nonneg.2 hh)]

/-- **At most one change.** Let `r` be the decision that costs more at date 0, let the debtor be
willing to take it without sanctions, and let the sanctioning country not lose claims by it. If the
other outcome is optimal at some weight and `r` at a larger one, `r` is optimal at the smaller one too:
the outcome never changes from the other decision to `r`. -/
theorem no_return (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : g.D.Best r (g.res g.x0))
    (hL : g.claim (!r) ≤ g.claim r) {η₁ η₂ : ℝ} (hη : 0 ≤ η₁) (h12 : η₁ < η₂)
    (o1 : g.Out η₁ (!r)) (o2 : g.Out η₂ r) : g.Out η₁ r := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  -- an outcome `r` that is at least as good at weight `η₁`
  suffices H : ∃ z, g.Adm z r ∧ x1 ≤ z ∧ g.harm z r ≤ g.harm x1 (!r) by
    obtain ⟨z, hz, hxz, hhz⟩ := H
    refine ⟨z, hz, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
    have s := h.S_mono a1.1 hz.1 hxz
    unfold pay
    nlinarith [mul_le_mul_of_nonneg_left hhz hη]
  rcases le_total (g.res x2) (g.res x1) with hm | hm
  · refine ⟨x1, ⟨a1.1, Debtor.best_up h.debtor hr a2.2 hm⟩, le_rfl, h.G_mono ?_⟩
    unfold Debtor.war; linarith
  · rcases le_total (g.res x2) (g.res g.x0) with hm0 | hm0
    · obtain ⟨z, hz, ez⟩ := exists_quantity h a1.1 (m := g.res x2) (by
        rw [uIcc_of_le (hm.trans hm0)]; exact ⟨hm, hm0⟩)
      refine ⟨z, ⟨⟨a1.1.1.trans hz.1, hz.2⟩, by rw [ez]; exact a2.2⟩, hz.1, ?_⟩
      unfold harm at hH ⊢
      rwa [ez]
    · exact ⟨g.x0, ⟨mem_x0 h, h0⟩, a1.1.2, (h.G_mono (war_mono hm0)).trans hH⟩

/-- **Small stakes.** If defaulting costs more at date 0 than paying and the difference is at least the
whole range of net oil revenue, the outcome never changes from default to repayment. -/
theorem no_return_small (h : g.Regular)
    (hR : ∀ x ∈ Icc 0 g.x0, ∀ x' ∈ Icc 0 g.x0, g.ρ x - g.ρ x' ≤ g.D.φ0 - g.D.κ) {η₁ η₂ : ℝ} (h12 : η₁ < η₂)
    (o1 : g.Out η₁ false) (o2 : g.Out η₂ true) : g.Out η₁ true := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  have hH' : g.harm x1 false ≤ g.harm x2 true := h.G_mono (by
    have := hR x1 a1.1 x2 a2.1
    unfold Debtor.war Debtor.now res
    simp only [Bool.false_eq_true, ite_false, ite_true]
    linarith)
  have e := le_antisymm hH hH'
  have h2 := b2 _ _ a1
  refine ⟨x2, a2, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
  unfold pay at h2 ⊢
  rw [e] at h2 ⊢
  linarith

/-- **No exposure to the oil price.** If the oil surplus of the sanctioning country does not depend on
the quantity, the outcome never changes from default to repayment, for every debtor. -/
theorem no_return_unexposed (hL : 0 ≤ g.L) (hS : ∀ x ∈ Icc 0 g.x0, ∀ x' ∈ Icc 0 g.x0, g.S x = g.S x')
    {η₁ η₂ : ℝ} (hη : 0 ≤ η₁) (h12 : η₁ < η₂) (o1 : g.Out η₁ false) (o2 : g.Out η₂ true) : g.Out η₁ true := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  refine ⟨x2, a2, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
  unfold pay claim
  rw [hS x1 a1.1 x2 a2.1]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  nlinarith [mul_le_mul_of_nonneg_left hH hη]

end Game

end QR01
