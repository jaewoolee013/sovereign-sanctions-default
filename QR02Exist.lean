import QR02ExistEdge
import QR02Spec

/-!
# Repayment priority, existence and attainment

The upper-bound criterion for each branch needs monotonicity but no continuity.
The geometric test and the interval theorem use continuity. The latter handle
all weights at once using the same point of the quantity interval.
-/
open Set QR02.Existence
namespace QR01.Game

/-- Surplus, debt recovery and damage on policies of label r. -/
def ScoresT (g : Game) (η : ℝ) (r : Bool) : Set ℝ :=
  (fun x => g.pay η x r) '' {x | g.AdmT x r}

/-- Only used for comparisons when the corresponding branch is nonempty. -/
noncomputable def TopT (g : Game) (η : ℝ) (r : Bool) : ℝ := sSup (g.ScoresT η r)

/-- An empty branch never attains its supremum. -/
def ReachesT (g : Game) (η : ℝ) (r : Bool) : Prop := g.TopT η r ∈ g.ScoresT η r

/-- The same b is used at all weights. -/
def GapT (g : Game) (η b : ℝ) : Prop :=
  ∀ x r, g.AdmT x r → g.S x + g.claim r - g.S b < η * (g.harm x r - g.harm b false)

/-- Last repayment if the endpoint defaults, supremum of strict defaults otherwise.
    Neither definition uses the sanctioner's objective. -/
def BorderT (g : Game) (b : ℝ) : Prop :=
  (¬g.D.Best true (g.res g.x0) ∧ IsGreatest {x | g.Adm x true} b) ∨
  (g.D.Best true (g.res g.x0) ∧ IsGreatest (closure g.DT) b)

variable {g : Game}

lemma topT_lub (h : g.Regular) {η : ℝ} (he : 0 ≤ η) {r : Bool} (hn : ∃ x, g.AdmT x r) :
    IsLUB (g.ScoresT η r) (g.TopT η r) := by
  obtain ⟨x, hx⟩ := hn
  refine isLUB_csSup ⟨_, x, hx, rfl⟩ ?_
  refine ⟨g.S g.x0 + g.claim r - η * g.G (g.D.war r g.D.y0), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hs := h.S_mono hy.1 (mem_x0 h) hy.1.2
  have hh : g.G (g.D.war r g.D.y0) ≤ g.harm y r :=
    h.G_mono (war_mono (le_add_of_nonneg_right (h.ρ_nonneg _ hy.1)))
  exact sub_le_sub (add_le_add_left hs _) (mul_le_mul_of_nonneg_left hh he)

/-- General branch test, even with discontinuous damage.
    If the other branch is empty its empty-set supremum never enters the comparison. -/
theorem outT_top_iff (h : g.Regular) {η : ℝ} (he : 0 ≤ η) (r : Bool) :
    g.OutT η r ↔ g.ReachesT η r ∧
      ((∃ y, g.AdmT y (!r)) → g.TopT η (!r) ≤ g.TopT η r) := by
  constructor
  · rintro ⟨x, hx, hm⟩
    have hu : ∀ s, (∃ y, g.AdmT y s) → g.TopT η s ≤ g.pay η x r := by
      intro s hn
      apply (topT_lub h he hn).2
      rintro _ ⟨y, hy, rfl⟩
      exact hm y s hy
    have eq : g.pay η x r = g.TopT η r := le_antisymm
      ((topT_lub h he ⟨x,hx⟩).1 ⟨x,hx,rfl⟩) (hu r ⟨x,hx⟩)
    exact ⟨⟨x,hx,eq⟩, fun hn => (hu _ hn).trans eq.le⟩
  · rintro ⟨⟨x,hx,eq⟩, hu⟩
    refine ⟨x,hx,fun y s hy => ?_⟩
    change g.pay η x r = g.TopT η r at eq
    rw [eq]
    have ub : g.pay η y s ≤ g.TopT η s := (topT_lub h he ⟨y,hy⟩).1 ⟨y,hy,rfl⟩
    by_cases es : s = r
    · simpa only [es] using ub
    · have es' : s = !r := by cases s <;> cases r <;> simp_all
      subst s
      exact ub.trans (hu ⟨y,hy⟩)

lemma topT_R (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η : ℝ} (he : 0 ≤ η) (hr : ∃ x, g.Adm x true) :
    g.ReachesT η true := by
  obtain ⟨x,hx,hm⟩ := (repay_compact h).exists_isMaxOn hr
    ((pay_cont h hS hG η true).mono fun _ hy => hy.1)
  have hlu := topT_lub h he (r := true) hr
  refine ⟨x,hx,le_antisymm (hlu.1 ⟨x,hx,rfl⟩) (hlu.2 ?_)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm hy

theorem topT_D (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η : ℝ} (he : 0 ≤ η) (hd : g.DT.Nonempty) :
    ∃ b ∈ closure g.DT, g.pay η b false = g.TopT η false := by
  obtain ⟨b,hb,hm⟩ := peakClosure g.dt_compact hd ((pay_cont h hS hG η false).mono g.dt_closed_sub)
  exact ⟨b,hb,hm.unique (topT_lub h he (r := false) hd)⟩

/-- In the two-branch case write a=TopT true, d=TopT false and A=ReachesT false.
    This table concerns labels. A label can have multiple maximizing quantities. -/
theorem fourT_iff (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η : ℝ} (he : 0 ≤ η)
    (hr : ∃ x, g.Adm x true) (hd : g.DT.Nonempty) :
    (g.OnlyT η true ↔ g.TopT η false ≤ g.TopT η true ∧
      (g.TopT η false < g.TopT η true ∨ ¬g.ReachesT η false)) ∧
    (g.OnlyT η false ↔ g.TopT η true < g.TopT η false ∧ g.ReachesT η false) ∧
    (g.BothT η ↔ g.TopT η true = g.TopT η false ∧ g.ReachesT η false) ∧
    (¬g.ExistsT η ↔ g.TopT η true < g.TopT η false ∧ ¬g.ReachesT η false) := by
  have ha : g.OutT η true ↔ g.TopT η false ≤ g.TopT η true :=
    (outT_top_iff h he true).trans ⟨fun t => t.2 hd, fun t => ⟨topT_R h hS hG he hr,fun _ => t⟩⟩
  have hb : g.OutT η false ↔ g.TopT η true ≤ g.TopT η false ∧ g.ReachesT η false :=
    (outT_top_iff h he false).trans ⟨fun t => ⟨t.2 hr,t.1⟩, fun t => ⟨t.2,fun _ => t.1⟩⟩
  have hc : g.ExistsT η ↔ g.OutT η true ∨ g.OutT η false := by
    simp only [ExistsT, Bool.exists_bool, or_comm]
  simp only [OnlyT, BothT, Bool.not_true, Bool.not_false, hc, ha, hb]
  rcases lt_trichotomy (g.TopT η true) (g.TopT η false) with hlt | heq | hgt
  · simp [hlt, hlt.le, hlt.ne, not_le.mpr hlt, not_lt.mpr hlt.le, and_comm]
  · simp [heq]
  · simp [hgt, hgt.le, hgt.ne', not_le.mpr hgt, not_lt.mpr hgt.le]

theorem no_R_only_D_T (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (η : ℝ) (hn : ¬ ∃ x, g.Adm x true) : g.OnlyT η false := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨g.x0, mem_x0 h⟩ (pay_cont h hS hG η false)
  refine ⟨⟨x, ⟨hx, ?_⟩, fun y s hy => ?_⟩, ?_⟩
  · have hh : ¬g.D.Best true (g.res x) := fun ht => hn ⟨x,hx,ht⟩
    simpa using hh
  · cases s
    · exact hm hy.1
    · exact absurd ⟨y,hy⟩ hn
  · rintro ⟨z,hz,_⟩
    exact hn ⟨z,hz⟩

theorem no_D_only_R_T (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (η : ℝ) (hn : ¬g.DT.Nonempty) : g.OnlyT η true := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨g.x0, mem_x0 h⟩ (pay_cont h hS hG η true)
  refine ⟨⟨x, ⟨hx, ?_⟩, fun y s hy => ?_⟩, ?_⟩
  · by_contra hh
    exact hn ⟨x,hx,by simpa using hh⟩
  · cases s
    · exact absurd ⟨y,hy⟩ hn
    · exact hm hy.1
  · rintro ⟨z,hz,_⟩
    exact hn ⟨z,hz⟩

lemma dt_ex_of_close {x : ℝ} (hx : x ∈ closure g.DT) : g.DT.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at hx
  exact hx

theorem borderT_last (h : g.Regular) (b : ℝ) : g.BorderT b ↔ IsGreatest g.ET b := by
  constructor
  · rintro (⟨hf,hb⟩ | ⟨hf,hb⟩)
    · obtain ⟨z,hz,he⟩ := et_last_R h hf ⟨b,hb.1⟩
      have eq := hb.unique hz
      subst z
      exact ⟨he, fun _ hx => hb.2 hx.1⟩
    · obtain ⟨z,hz,he⟩ := et_last_D h hf (dt_ex_of_close hb.1)
      have eq := hb.unique hz
      subst z
      exact ⟨he, fun _ hx => hb.2 hx.2⟩
  · intro hb
    by_cases hf : g.D.Best true (g.res g.x0)
    · obtain ⟨z,hz,he⟩ := et_last_D h hf (dt_ex_of_close hb.1.2)
      exact Or.inr ⟨hf,hb.1.2,fun _ hx => (hz.2 hx).trans (hb.2 he)⟩
    · obtain ⟨z,hz,he⟩ := et_last_R h hf ⟨b,hb.1.1⟩
      exact Or.inl ⟨hf,hb.1.1,fun _ hx => (hz.2 hx).trans (hb.2 he)⟩

theorem borderT_iff_nonempty (h : g.Regular) :
    (∃ b, g.BorderT b) ↔ (∃ x, g.Adm x true) ∧ g.DT.Nonempty := by
  constructor
  · rintro ⟨b,hb⟩
    have hh := ((borderT_last h b).mp hb).1
    exact ⟨⟨b,hh.1⟩,dt_ex_of_close hh.2⟩
  · rintro ⟨hr,hd⟩
    obtain ⟨b,hb⟩ := et_last h hr hd
    exact ⟨b,(borderT_last h b).mpr hb⟩

lemma equal_cost_repay_T (h : g.Regular) (hk : g.D.φ0 = g.D.κ) {x y : ℝ}
    (hx : g.Adm x true) (hy : y ∈ Icc 0 g.x0) : g.Adm y true := by
  have hs := hx.2.2 (feasible_default h hx.1)
  have hf := feasible_default h hy
  refine ⟨hy, ?_, fun _ => ?_⟩
  · simpa [Debtor.Feasible, Debtor.war, Debtor.now, hk] using hf
  · simp only [Debtor.value, Debtor.war, Debtor.now, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, hk] at hs ⊢
    linarith

lemma dr_front (h : g.Regular) (hk : g.D.φ0 ≤ g.D.κ) {x y : ℝ}
    (hr : g.Adm x true) (hd : y ∈ g.DT) : g.res y < g.res x := by
  rcases hk.eq_or_lt with eq | ht
  · exact absurd (equal_cost_repay_T h eq hr hd.1).2 (dt_miss hd)
  have hcost : g.D.now (!true) < g.D.now true := by simpa [Debtor.now] using ht
  exact lt_of_not_ge fun hc => dt_miss hd (Debtor.best_up h.debtor hcost hr.2 hc)

/-- All missing default actions leave the same resources, also when a
    repayment affordability boundary is responsible for their removal. -/
theorem et_same_res (h : g.Regular) {x y : ℝ} (hx : x ∈ g.ET) (hy : y ∈ g.ET) :
    g.res x = g.res y := by
  rcases le_or_gt g.D.φ0 g.D.κ with hk | hk
  · have hc := (res_cont h).mono g.dt_closed_sub
    exact le_antisymm (onClosure hc (fun _ hd => (dr_front h hk hy.1 hd).le) x hx.2)
      (onClosure hc (fun _ hd => (dr_front h hk hx.1 hd).le) y hy.2)
  · exact et_tie_res h hk hx.1 (dt_close_adm h hk hx.2) hy

lemma borderT_pay (h : g.Regular) {x b : ℝ} (hx : x ∈ g.ET) (hb : g.BorderT b) (η : ℝ) :
    g.pay η x false ≤ g.pay η b false := by
  have hm := (borderT_last h b).mp hb
  unfold pay harm
  rw [et_same_res h hx hm.1]
  linarith [h.S_mono hx.1.1 hm.1.1.1 (hm.2 hx)]

/-- Empty branches were handled separately. With both branches present,
    compare actual defaults to a single number to decide attainment. -/
theorem reachesT_D_iff (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η b : ℝ} (he : 0 ≤ η) (hb : g.BorderT b) :
    g.ReachesT η false ↔ ∃ y ∈ g.DT, g.pay η b false ≤ g.pay η y false := by
  have heB := ((borderT_last h b).mp hb).1
  have hd := dt_ex_of_close heB.2
  have hlu := topT_lub h he (r := false) hd
  constructor
  · rintro ⟨y,hy,ey⟩
    change g.pay η y false = g.TopT η false at ey
    refine ⟨y,hy,?_⟩
    rw [ey]
    exact onClosure ((pay_cont h hS hG η false).mono g.dt_closed_sub)
      (fun x hx => hlu.1 ⟨x,hx,rfl⟩) b heB.2
  · rintro ⟨y,hy,hm⟩
    obtain ⟨z,hz,ez⟩ := topT_D h hS hG he hd
    by_cases ht : g.D.Best true (g.res z)
    · have hzet : z ∈ g.ET := ⟨⟨g.dt_closed_sub hz,ht⟩,hz⟩
      refine ⟨y,hy,le_antisymm (hlu.1 ⟨y,hy,rfl⟩) ?_⟩
      exact ez.ge.trans ((borderT_pay h hzet hb η).trans hm)
    · exact ⟨z,⟨g.dt_closed_sub hz, by simpa using ht⟩,ez⟩

lemma gapT_pay (g : Game) (η b : ℝ) : g.GapT η b ↔
    ∀ x r, g.AdmT x r → g.pay η x r < g.pay η b false := by
  unfold GapT pay
  have he : g.claim false = 0 := rfl
  constructor <;> intro h x r hx <;> specialize h x r hx <;> linarith

/-- The test uses the quantity border and pointwise comparisons with its
    excluded default. Equality at any single admissible pair ensures attainment. -/
theorem no_optT_iff (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η : ℝ} (he : 0 ≤ η) :
    ¬g.ExistsT η ↔ g.D.κ < g.D.φ0 ∧ ∃ b, g.BorderT b ∧ g.GapT η b := by
  constructor
  · intro hn
    have hr : ∃ x, g.Adm x true := by
      by_contra hnr
      exact hn ⟨false,(no_R_only_D_T h hS hG η hnr).1⟩
    have hd : g.DT.Nonempty := by
      by_contra hnd
      exact hn ⟨true,(no_D_only_R_T h hS hG η hnd).1⟩
    obtain ⟨b,hb⟩ := (borderT_iff_nonempty h).mpr ⟨hr,hd⟩
    have hm := ((fourT_iff h hS hG he hr hd).2.2.2).mp hn
    obtain ⟨z,hz,ez⟩ := topT_D h hS hG he hd
    have hzR : g.D.Best true (g.res z) := by
      by_contra hnr
      exact hm.2 ⟨z,⟨g.dt_closed_sub hz,by simpa using hnr⟩,ez⟩
    have htop : g.TopT η false ≤ g.pay η b false :=
      ez.ge.trans (borderT_pay h ⟨⟨g.dt_closed_sub hz,hzR⟩,hz⟩ hb η)
    have gap : ∀ x r, g.AdmT x r → g.pay η x r < g.pay η b false := by
      intro x r hx
      cases r
      · have hlt : g.pay η x false < g.TopT η false :=
          lt_of_le_of_ne ((topT_lub h he (r := false) hd).1 ⟨x,hx,rfl⟩)
            (fun e => hm.2 ⟨x,hx,e⟩)
        exact hlt.trans_le htop
      · have hle : g.pay η x true ≤ g.TopT η true :=
          (topT_lub h he (r := true) hr).1 ⟨x,hx,rfl⟩
        exact hle.trans_lt (hm.1.trans_le htop)
    refine ⟨?_,b,hb,(g.gapT_pay η b).mpr gap⟩
    exact lt_of_not_ge fun hk => not_lt.mpr (repay_dominates_T h hk he b)
      (gap b true ((borderT_last h b).mp hb).1.1)
  · rintro ⟨_,b,hb,hgap⟩ ⟨r,x,ho⟩
    exact not_lt.mpr (optT_dclosure h hS hG ho ((borderT_last h b).mp hb).1.2)
      ((g.gapT_pay η b).mp hgap x r ho.1)

theorem existsT_front (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hk : g.D.φ0 ≤ g.D.κ) {η : ℝ} (he : 0 ≤ η) : g.ExistsT η := by
  by_contra hn
  exact not_lt.mpr hk ((no_optT_iff h hS hG he).mp hn).1

theorem existsT_iff_border (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η b : ℝ} (he : 0 ≤ η) (hb : g.BorderT b) :
    g.ExistsT η ↔ ∃ x r, g.AdmT x r ∧ g.pay η b false ≤ g.pay η x r := by
  constructor
  · rintro ⟨r,x,ho⟩
    exact ⟨x,r,ho.1,optT_dclosure h hS hG ho ((borderT_last h b).mp hb).1.2⟩
  · rintro ⟨x,r,hx,hpay⟩
    by_contra hn
    obtain ⟨_,z,hz,hgap⟩ := (no_optT_iff h hS hG he).mp hn
    have eq := ((borderT_last h b).mp hb).unique ((borderT_last h z).mp hz)
    subst z
    exact not_lt.mpr hpay ((g.gapT_pay η b).mp hgap x r hx)

/-- There is at most one interval of nonexistence. No open- or closed-endpoint
    assumption is made about the intersection of strict half-lines. -/
theorem missingT_interval (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {l m u : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u)
    (hnl : ¬g.ExistsT l) (hnu : ¬g.ExistsT u) : ¬g.ExistsT m := by
  obtain ⟨hk,b,hb,hgl⟩ := (no_optT_iff h hS hG hl).mp hnl
  obtain ⟨_,z,hz,hgu⟩ := (no_optT_iff h hS hG (hl.trans (hlm.trans hmu))).mp hnu
  have eq := ((borderT_last h b).mp hb).unique ((borderT_last h z).mp hz)
  subst z
  refine (no_optT_iff h hS hG (hl.trans hlm)).mpr ⟨hk,b,hb,(g.gapT_pay m b).mpr ?_⟩
  intro x r hx
  exact affineGap hlm hmu ((g.gapT_pay l b).mp hgl x r hx) ((g.gapT_pay u b).mp hgu x r hx)

end QR01.Game
