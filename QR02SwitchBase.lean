import QR02Spec
import QR01Main
/-!
# Q-R02. Priority transfer, including zero claims

Proof fragments adapted from Q-R01 Controls, Game and Four. No continuity
of G or existence of an optimizer at intermediate weights is used.
-/
open Set
namespace QR01.Game
variable {g : Game}

lemma admR_eq {x : ℝ} : g.AdmT x true ↔ g.Adm x true := by
  simp [AdmT, Adm]

lemma admD_eq {x : ℝ} : g.AdmT x false ↔ x ∈ Icc 0 g.x0 ∧ ¬g.D.Best true (g.res x) := by
  simp [AdmT]

lemma optR_to_priority (h : g.Regular) {η x : ℝ} (ho : g.Opt η x true) :
    g.OptT η x true :=
  ⟨admR_eq.mpr ho.1, fun y r hy => ho.2 y r (admT_adm h hy)⟩

/-- If L is zero, removed D ties can change the status from both to R.
    Every retained optimizer is still an original optimizer for d ≤ 0. -/
lemma priority_to_opt_front (h : g.Regular) (hκ : g.D.φ0 ≤ g.D.κ) {η : ℝ}
    (hη : 0 ≤ η) {x : ℝ} {r : Bool} : g.OptT η x r → g.Opt η x r := by
  have hL := h.L_nonneg
  have tie : ∀ x, x ∈ Icc 0 g.x0 → g.pay η x false + g.L ≤ g.pay η x true := by
    intro x _
    have w : g.harm x true ≤ g.harm x false := h.G_mono (by
      unfold Debtor.war Debtor.now; simp only [Bool.false_eq_true, ite_false, ite_true]; linarith)
    unfold pay claim
    simp only [Bool.false_eq_true, ite_false, ite_true]
    nlinarith [mul_le_mul_of_nonneg_left w hη]
  rintro ⟨a, b⟩
  refine ⟨admT_adm h a, fun x' r' hx' => ?_⟩
  cases r'
  · by_cases ht : g.D.Best true (g.res x')
    · have := b x' true ⟨hx'.1, by simpa using ht⟩
      linarith [tie x' hx'.1]
    · exact b x' false ⟨hx'.1, by simpa using ht⟩
  · exact b x' true ⟨hx'.1, by simpa using hx'.2⟩

theorem priority_front_equiv (h : g.Regular) (hκ : g.D.φ0 ≤ g.D.κ) (hL : 0 < g.L)
    {η : ℝ} (hη : 0 ≤ η) (r : Bool) : g.OnlyT η r ↔ g.Only η r := by
  simp only [OnlyT, OutT, Only, Out, tie_irrelevant h hκ hL hη]

theorem priority_front_D (h : g.Regular) (hκ : g.D.φ0 ≤ g.D.κ) {η : ℝ}
    (hη : 0 ≤ η) (ho : g.OnlyT η false) : g.Only η false := by
  obtain ⟨⟨x,hx⟩,hn⟩ := ho
  exact ⟨⟨x,priority_to_opt_front h hκ hη hx⟩,fun ⟨y,hy⟩ => hn ⟨y,optR_to_priority h hy⟩⟩

theorem priority_interval (h : g.Regular) (hκ : g.D.φ0 < g.D.κ)
    (hf : ¬g.D.Best true (g.res g.x0)) :
    ¬ Changes g.OnlyT 2 true ∧ ¬ Changes g.OnlyT 3 false := by
  have main : ¬ Changes g.OnlyT 2 true := by
    rintro ⟨η,hm,h0,ho⟩
    have o0 := (ho 0 (by decide)).1
    have o1 := (ho 1 (by decide)).2
    have o2 := (ho 2 (by decide)).1
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide), Bool.not_not] at o1
    obtain ⟨x,hx⟩ := o0
    obtain ⟨z,hz⟩ := o2
    have h1 := (hm 0 1 (by decide) (by decide)).le
    have h2 := (hm 1 2 (by decide) (by decide)).le
    obtain ⟨y,hy⟩ := interval h (r := true) (by simpa [Debtor.now] using hκ) hf h1 h2
      ⟨x,priority_to_opt_front h hκ.le h0 hx⟩
      ⟨z,priority_to_opt_front h hκ.le (h0.trans (h1.trans h2)) hz⟩ h0
    exact o1 ⟨y,optR_to_priority h hy⟩
  exact ⟨main,fun hc => main hc.tail⟩

theorem priority_front_R (h : g.Regular) (hκ : g.D.φ0 < g.D.κ)
    (hf : g.D.Best true (g.res g.x0)) :
    ¬ Changes g.OnlyT 1 false ∧ ¬ Changes g.OnlyT 2 true := by
  have main : ¬ Changes g.OnlyT 1 false := by
    rintro ⟨η,hm,h0,ho⟩
    have o0 := ho 0 (by decide)
    have o1 := (ho 1 (by decide)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    obtain ⟨y,hy⟩ := o1
    have h1 := hm 0 1 (by decide) (by decide)
    have hd := priority_front_D h hκ.le h0 o0
    exact hd.2 (no_return h (r := true) (by simpa [Debtor.now] using hκ) hf
      (by simpa [claim] using h.L_nonneg) h0 h1 hd.1
      ⟨y, priority_to_opt_front h hκ.le (h0.trans h1.le) hy⟩)
  exact ⟨main,fun hc => main hc.tail⟩

theorem priority_equal (h : g.Regular) (hκ : g.D.κ = g.D.φ0) (r : Bool) :
    ¬ Changes g.OnlyT 1 r := by
  have key : ∀ {x y : ℝ}, g.AdmT x false → g.AdmT y true → False := by
    intro x y hx hy
    apply (admD_eq.mp hx).2
    have hh := (admR_eq.mp hy).2.2 (feasible_default h hy.1)
    have hfx := feasible_default h hx.1
    refine ⟨by simpa [Debtor.Feasible,Debtor.war,Debtor.now,hκ] using hfx,fun _ => ?_⟩
    simp only [Debtor.value, Debtor.war, Debtor.now, hκ, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, add_le_add_iff_left] at hh ⊢
    exact hh
  rintro ⟨η,-,-,ho⟩
  have o0 := (ho 0 (by decide)).1
  have o1 := (ho 1 (by decide)).1
  rw [ite_eq_left (by decide)] at o0
  rw [ite_eq_right (by decide)] at o1
  obtain ⟨x,hx⟩ := o0
  obtain ⟨y,hy⟩ := o1
  cases r
  · exact key hx.1 hy.1
  · exact key hy.1 hx.1

theorem priority_harm_antitone {η η' x x' : ℝ} {r r' : Bool} (hη : η < η') (h : g.OptT η x r) (h' : g.OptT η' x' r') :
    g.harm x' r' ≤ g.harm x r := by
  have h1 := h.2 _ _ h'.1
  have h2 := h'.2 _ _ h.1
  unfold pay at h1 h2
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hη) (sub_pos.2 (not_le.1 hc))]

/-- With a unique outcome every play with the other outcome is strictly worse than an optimal play. -/
lemma strictly_betterT {t x y : ℝ} {r : Bool} (ho : g.OnlyT t r) (hx : g.OptT t x r) (hy : g.AdmT y (!r)) : g.pay t y (!r) < g.pay t x r := by
  by_contra hc
  exact ho.2 ⟨y, hy, fun x' r' hx' => (hx.2 _ _ hx').trans (not_lt.1 hc)⟩

/-- When the outcome changes, damage falls strictly. -/
lemma harm_strictT {a b x y : ℝ} {r : Bool} (hab : a < b) (oa : g.OnlyT a r) (hx : g.OptT a x r) (hy : g.OptT b y (!r)) :
    g.harm y (!r) < g.harm x r := by
  refine lt_of_le_of_ne (priority_harm_antitone hab hx hy) fun e => ?_
  have k1 := strictly_betterT oa hx hy.1
  have k2 := hy.2 _ _ hx.1
  unfold pay at k1 k2
  rw [e] at k1 k2
  linarith

/-- Default at a lower and repayment at a higher weight: default without sanctions leaves more for the war than that repayment. -/
lemma reversal_topT (h : g.Regular) (h0 : ¬ g.D.Best true (g.res g.x0)) {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (oa : g.OnlyT a false)
    (hx : g.OptT b x true) : g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ g.x0 := by
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  have key : ∀ y, g.OptT a y false → g.ρ x + (g.D.φ0 - g.D.κ) < g.ρ y := by
    intro y hy
    by_contra hc
    refine absurd (harm_strictT hab oa hy (by simpa using hx)) (not_lt.2 ?_)
    simp only [Bool.not_false]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  obtain ⟨y, hy⟩ := oa.1
  rcases le_total (g.ρ y) (g.ρ g.x0) with c | c
  · exact (key y hy).trans_le c
  · refine key g.x0 ⟨admD_eq.mpr ⟨mem_x0 h,h0⟩, fun x' r' hx' => (hy.2 _ _ hx').trans ?_⟩
    have c1 := h.S_mono hy.1.1 (mem_x0 h) hy.1.1.2
    have c2 : g.harm g.x0 false ≤ g.harm y false := h.G_mono (by rw [hDf, hDf]; linarith)
    unfold pay
    nlinarith [mul_le_mul_of_nonneg_left c2 ha]


theorem priority_small (h : g.Regular) (hf : ¬g.D.Best true (g.res g.x0))
    (hρ : g.ρ g.x0 ≤ g.D.φ0 - g.D.κ) :
    ¬ Changes g.OnlyT 1 false ∧ ¬ Changes g.OnlyT 2 true := by
  have main : ¬ Changes g.OnlyT 1 false := by
    rintro ⟨η,hm,h0,ho⟩
    have o0 := ho 0 (by decide)
    have o1 := (ho 1 (by decide)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    obtain ⟨x,hx⟩ := o1
    have htop := reversal_topT h hf h0 (hm 0 1 (by decide) (by decide)) o0 hx
    linarith [h.ρ_nonneg x hx.1.1]
  exact ⟨main,fun hc => main hc.tail⟩

end QR01.Game
