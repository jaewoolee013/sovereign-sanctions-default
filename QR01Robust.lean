import QR01Primitive
import QR01Exist

/-!
# Q-R01, when do the debtor and the oil revenue alone rule out a change from default to repayment?

The debtor, net revenue and damage are fixed. The oil surplus of the sanctioning country (any continuous nondecreasing
function of the quantity) and the value of its claims vary.
-/

open Set

namespace QR01

namespace Game

/-- The same debtor, revenue and damage, another surplus and other claims. -/
def withSurplus (g : Game) (S : ℝ → ℝ) (L : ℝ) : Game := { g with S := S, L := L }

variable {g : Game}

/-- **A sufficient condition in terms of the debtor and revenue only.** If default without sanctions leaves no more for the war than
any repayment that a limit can induce, the outcome never changes from default to repayment. -/
theorem no_reversal (h : g.Regular) (hD : g.Adm g.x0 false)
    (hw : ∀ y, g.Adm y true → g.D.war false (g.res g.x0) ≤ g.D.war true (g.res y)) {η₁ η₂ : ℝ} (hη : 0 ≤ η₁) (h12 : η₁ < η₂)
    (o1 : g.Out η₁ false) (o2 : g.Out η₂ true) : g.Out η₁ true := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  have h0 : g.harm g.x0 false ≤ g.harm x2 true := h.G_mono (hw x2 a2)
  have s := h.S_mono a1.1 (mem_x0 h) a1.1.2
  have c := b2 _ _ hD
  refine ⟨x2, a2, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
  unfold pay at c ⊢
  nlinarith [mul_le_mul_of_nonneg_right h12.le (sub_nonneg.2 h0), mul_le_mul_of_nonneg_left (h0.trans hH) hη]

lemma sharp_regular (h : g.Regular) {S : ℝ → ℝ} {L : ℝ} (hS : MonotoneOn S (Icc 0 g.x0)) (hL : 0 < L) : (g.withSurplus S L).Regular :=
  ⟨h.debtor, h.x0_nonneg, h.ρ_cont, h.ρ_nonneg, hS, h.G_mono, hL.le⟩

/-- **How a reversal arises.** The debtor strictly prefers default without sanctions, and some repayment does less damage than that default.
Then there are a quantity `s` below the free one and a number `L` between 0 and 1 such that the outcome changes from default to repayment for
every surplus that is zero up to `s` and reaches `θ > 0` at the free quantity, with claims `θ L`. -/
theorem reversal_of (h : g.Regular) (hGc : Continuous g.G) (h0 : ¬ g.D.Best true (g.res g.x0)) {y1 : ℝ} (hy1 : g.Adm y1 true)
    (hlt : g.harm y1 true < g.harm g.x0 false) :
    ∃ s L, 0 ≤ s ∧ s < g.x0 ∧ 0 < L ∧ L < 1 ∧ ∀ (S : ℝ → ℝ) (θ : ℝ), 0 < θ → MonotoneOn S (Icc 0 g.x0) → ContinuousOn S (Icc 0 g.x0) →
      (∀ y ∈ Icc 0 s, S y = 0) → S g.x0 = θ → Changes (g.withSurplus S (θ * L)).Only 1 false := by
  have hfree : g.Adm g.x0 false := by simpa using adm_other h (r := true) (mem_x0 h) h0
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = (g.harm g.x0 false - g.harm y1 true) / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; linarith
  have hx0 : 0 < g.x0 := by
    refine lt_of_le_of_ne h.x0_nonneg fun e => h0 ?_
    have : y1 = g.x0 := le_antisymm hy1.1.2 (by rw [← e]; exact hy1.1.1)
    rw [← this]; exact hy1.2
  -- near the free quantity there is no repayment, and default does more damage than `y1`
  have hcD : ContinuousOn (fun y => g.harm y false) (Icc 0 g.x0) := by
    unfold harm Debtor.war
    exact hGc.comp_continuousOn ((res_cont h).sub continuousOn_const)
  have ev1 : ∀ᶠ y in nhdsWithin g.x0 (Icc 0 g.x0), g.harm y1 true + δ < g.harm y false :=
    (hcD g.x0 (mem_x0 h)).eventually (lt_mem_nhds (by rw [hδe]; linarith))
  have ev2 : ∀ᶠ y in nhdsWithin g.x0 (Icc 0 g.x0), ¬ g.Adm y true := by
    have : {y | g.Adm y true}ᶜ ∈ nhds g.x0 := (repay_compact h).isClosed.isOpen_compl.mem_nhds fun hy => h0 hy.2
    exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds this) fun y hy => hy
  obtain ⟨s, hs0, hsx, hs⟩ : ∃ s, 0 ≤ s ∧ s < g.x0 ∧ ∀ y ∈ Icc s g.x0, g.harm y1 true + δ < g.harm y false ∧ ¬ g.Adm y true := by
    have ev := ev1.and ev2
    rw [Filter.eventually_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter] at ev
    obtain ⟨V, hV, hsub⟩ := ev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨max 0 (g.x0 - ε / 2), le_max_left _ _, max_lt hx0 (by linarith), fun y hy => hsub ⟨hball ?_, ?_⟩⟩
    · have := (le_max_right 0 (g.x0 - ε / 2)).trans hy.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2]
    · exact ⟨(le_max_left _ _).trans hy.1, hy.2⟩
  have hRs : ∀ y, g.Adm y true → y ≤ s := fun y hy => by
    by_contra hc'
    exact (hs y ⟨(not_le.1 hc').le, hy.1.2⟩).2 hy
  -- claims and weight
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = g.G (g.D.y0 - g.D.φ0) := ⟨_, rfl⟩
  have low : ∀ y, g.Adm y false → Gm ≤ g.harm y false := by
    intro y hy
    rw [hGm]
    refine h.G_mono ?_
    have := h.ρ_nonneg y hy.1
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false]; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = |g.harm y1 true - Gm| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact abs_nonneg _
  have hM1 : g.harm y1 true - Gm ≤ M := by rw [hM]; exact le_abs_self _
  obtain ⟨L, hL⟩ : ∃ L, L = (M + δ) / (M + 2 * δ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (M + δ) := ⟨_, rfl⟩
  have d1 : 0 < M + δ := by linarith
  have d2 : 0 < M + 2 * δ := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hL1 : L < 1 := by rw [hL, div_lt_one d2]; linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have k1 : 1 - L < t * δ := by
    rw [hL, ht, show 1 - (M + δ) / (M + 2 * δ) = δ / (M + 2 * δ) by field_simp; ring, one_div_mul_eq_div]
    exact div_lt_div_of_pos_left hδ d1 (by linarith)
  have k2 : t * M < L := by
    rw [hL, ht, one_div_mul_eq_div, div_lt_div_iff₀ d1 d2]
    nlinarith
  refine ⟨s, L, hs0, hsx, hL0, hL1, fun S θ hθ hSm hSc hSs hSx => ?_⟩
  have hS1 : ∀ y ∈ Icc 0 g.x0, S y ≤ θ := fun y hy => by rw [← hSx]; exact hSm hy (mem_x0 h) hy.2
  have hS0 : ∀ y ∈ Icc 0 g.x0, 0 ≤ S y := fun y hy => by
    rw [← hSs 0 ⟨le_rfl, hs0⟩]; exact hSm ⟨le_rfl, h.x0_nonneg⟩ hy hy.1
  have hSR : ∀ y, g.Adm y true → S y = 0 := fun y hy => hSs y ⟨hy.1.1, hRs y hy⟩
  have pD : ∀ η y, (g.withSurplus S (θ * L)).pay η y false = S y + 0 - η * g.harm y false := fun η y => rfl
  have pR : ∀ η y, (g.withSurplus S (θ * L)).pay η y true = S y + θ * L - η * g.harm y true := fun η y => rfl
  refine ⟨fun i => if i = 0 then 0 else θ * t, fun i j hij hj => ?_, le_rfl, fun i hi => ?_⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa using mul_pos hθ ht0
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · -- weight zero
      have hθL : θ * L < θ := by nlinarith
      simp only [ite_true, Even.zero]
      constructor
      · refine ⟨g.x0, hfree, fun y r hy => ?_⟩
        cases r
        · rw [pD, pD, hSx]; linarith [hS1 y hy.1]
        · rw [pD, pR, hSx, hSR y hy]; linarith
      · rintro ⟨y, hy, hb⟩
        have := hb g.x0 false hfree
        rw [Bool.not_false, pD, pR, hSx, hSR y hy] at this
        linarith
    · -- weight `θ t`: repayment at `y1` is better than every default
      have e : (if Even 1 then false else !false) = true := by simp
      rw [e]
      simp only [one_ne_zero, ite_false]
      have hno : ¬ (g.withSurplus S (θ * L)).Out (θ * t) false := by
        rintro ⟨y, hy, hb⟩
        have hy' : g.Adm y false := hy
        have := hb y1 true hy1
        rw [pD, pR, hSR y1 hy1] at this
        have goal : S y + 0 - θ * t * g.harm y false < 0 + θ * L - θ * t * g.harm y1 true := by
          rcases le_total y s with hys | hys
          · rw [hSs y ⟨hy'.1.1, hys⟩]
            have a1 := mul_le_mul_of_nonneg_left (low y hy') ht0.le
            have a2 := mul_le_mul_of_nonneg_left hM1 ht0.le
            have : 0 < θ * (L - t * (g.harm y1 true - g.harm y false)) := mul_pos hθ (by linarith)
            linarith
          · have h1 := mul_lt_mul_of_pos_left (hs y ⟨hys, hy'.1.2⟩).1 ht0
            have h2 := hS1 y hy'.1
            have : 0 < θ * (L - 1 + t * (g.harm y false - g.harm y1 true)) := mul_pos hθ (by linarith)
            linarith
        exact absurd this (not_le.2 goal)
      exact ⟨(exists_opt (sharp_regular h hSm (mul_pos hθ hL0)) hSc hGc (mul_pos hθ ht0).le).resolve_right hno, hno⟩

/-- **Exact condition.** Suppose that the debtor strictly prefers default without sanctions. The outcome changes from default to repayment
for no surplus and no claims of the sanctioning country if and only if default without sanctions leaves no more for the war
than any repayment that a limit can induce. -/
theorem no_reversal_iff (h : g.Regular) (hGs : StrictMono g.G) (hGc : Continuous g.G) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    (∀ S : ℝ → ℝ, ∀ L : ℝ, Monotone S → Continuous S → 0 < L → ¬ Changes (g.withSurplus S L).Only 1 false) ↔
      ∀ y, g.Adm y true → g.D.war false (g.res g.x0) ≤ g.D.war true (g.res y) := by
  have hfree : g.Adm g.x0 false := by simpa using adm_other h (r := true) (mem_x0 h) h0
  constructor
  · intro H y1 hy1
    by_contra hc
    obtain ⟨s, L, -, hsx, hL0, -, hR⟩ := reversal_of h hGc h0 hy1 (hGs (not_le.1 hc))
    have hsx' : 0 < g.x0 - s := sub_pos.2 hsx
    -- surplus: zero up to `s`, then rising
    have hSm : Monotone fun y => max 0 (y - s) := fun y z hyz => max_le_max le_rfl (by linarith)
    have hSc : Continuous fun y : ℝ => max 0 (y - s) := continuous_const.max (continuous_id.sub continuous_const)
    exact H _ _ hSm hSc (mul_pos hsx' hL0) (hR _ _ hsx' (hSm.monotoneOn _) hSc.continuousOn
      (fun y hy => max_eq_left (by linarith [hy.2])) (max_eq_right hsx'.le))
  · intro H S L hS _ hL
    refine (changes_of_no_return fun η₁ η₂ h1 h12 o1 o2 => ?_).1
    exact no_reversal (g := g.withSurplus S L) (sharp_regular h (hS.monotoneOn _) hL) hfree H h1 h12 o1 o2

/-- In the case without a bound the condition says: net revenue without sanctions is at most the date 0 cost difference. -/
lemma condition_back (h : g.Regular) (hρ0 : g.ρ 0 = 0) (hκ : g.D.κ < g.D.φ0) (he : ∃ y, g.Adm y true) :
    (∀ y, g.Adm y true → g.D.war false (g.res g.x0) ≤ g.D.war true (g.res y)) ↔ g.ρ g.x0 ≤ g.D.φ0 - g.D.κ := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · intro H
    -- the full embargo induces repayment
    have a0 : g.Adm 0 true := by
      obtain ⟨y, hy⟩ := he
      have h0I : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
      refine ⟨h0I, ?_⟩
      by_contra hn
      have hd := (adm_other h h0I hn).2
      have hle : g.res 0 ≤ g.res y := by unfold res; rw [hρ0]; linarith [h.ρ_nonneg y hy.1]
      rcases hle.eq_or_lt with e | e
      · exact hn (by rw [e]; exact hy.2)
      · exact (Debtor.best_strict h.debtor hr (by simpa using hd) e).2 (by simpa using hy.2)
    have := H 0 a0
    rw [hρ0] at this; linarith
  · intro H y hy
    have := h.ρ_nonneg y hy.1
    linarith

end Game

end QR01
