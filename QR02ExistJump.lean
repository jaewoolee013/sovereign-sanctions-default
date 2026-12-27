import QR02ExistShape

/-! No continuity of G. The graph of realized quantity and damage is compactified
    separately for each response. A missing maximum must be at an unattainable
    default boundary or an upward jump of the damage function. -/

open Set Filter Topology

namespace QR01.Game

def PlotT (g : Game) (r : Bool) : Set (ℝ × ℝ) :=
  {t | g.AdmT t.1 r ∧ t.2 = g.harm t.1 r}

def PlotPay (g : Game) (η : ℝ) (r : Bool) (t : ℝ × ℝ) : ℝ :=
  g.S t.1 + g.claim r - η * t.2

def PlotGap (g : Game) (η : ℝ) (r : Bool) (t : ℝ × ℝ) : Prop :=
  ∀ y s, g.AdmT y s → g.pay η y s < g.PlotPay η r t

variable {g : Game}

lemma plot_compact (h : g.Regular) (r : Bool) : IsCompact (closure (g.PlotT r)) := by
  obtain ⟨a,_,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨g.x0,mem_x0 h⟩ h.ρ_cont
  have hc : IsCompact (Icc 0 g.x0 ×ˢ Icc (g.G (g.D.war r g.D.y0)) (g.harm a r)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro t ⟨ht,he⟩
  refine ⟨ht.1,?_⟩
  rw [he]
  exact ⟨h.G_mono (war_mono (le_add_of_nonneg_right (h.ρ_nonneg t.1 ht.1))),
    h.G_mono (war_mono (by unfold res; exact add_le_add_right (hm ht.1) _))⟩

lemma plot_fst {t : ℝ × ℝ} {r : Bool} (ht : t ∈ closure (g.PlotT r)) :
    t.1 ∈ Icc 0 g.x0 :=
  isClosed_Icc.closure_subset ((continuous_fst.continuousWithinAt).mem_closure ht (fun _ hx => hx.1.1))

lemma plot_cont (hS : ContinuousOn g.S (Icc 0 g.x0)) (η : ℝ) (r : Bool) :
    ContinuousOn (g.PlotPay η r) (closure (g.PlotT r)) :=
  ((hS.comp continuous_fst.continuousOn (fun _ ht => plot_fst ht)).add continuousOn_const).sub
    (continuousOn_const.mul continuous_snd.continuousOn)

lemma plot_upper (hS : ContinuousOn g.S (Icc 0 g.x0)) {η : ℝ} {x : ℝ} {s : Bool}
    (ho : g.OptT η x s) {r : Bool} {t : ℝ × ℝ} (ht : t ∈ closure (g.PlotT r)) :
    g.PlotPay η r t ≤ g.pay η x s := by
  refine ContinuousWithinAt.closure_le ht (((plot_cont hS η r) t ht).mono subset_closure)
    continuousWithinAt_const ?_
  rintro p ⟨hp,he⟩
  unfold PlotPay
  rw [he]
  exact ho.2 _ _ hp

/-- A pointwise test using only the primitive payoff graph, including at jumps. -/
theorem no_optT_plot (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (η : ℝ) :
    ¬g.ExistsT η ↔ ∃ r t, t ∈ closure (g.PlotT r) ∧ g.PlotGap η r t := by
  let C (r : Bool) := (g.PlotPay η r) '' closure (g.PlotT r)
  have hc : ∀ r, IsCompact (C r) := fun r =>
    (plot_compact h r).image_of_continuousOn (plot_cont hS η r)
  have hm : ∀ x r, g.AdmT x r → g.pay η x r ∈ C true ∪ C false := by
    intro x r hx
    have hx' : g.pay η x r ∈ C r :=
      ⟨(x,g.harm x r),subset_closure (s := g.PlotT r) ⟨hx,rfl⟩,rfl⟩
    cases r
    · exact Or.inr hx'
    · exact Or.inl hx'
  have hn : (C true ∪ C false).Nonempty := by
    by_cases hf : g.D.Best true (g.res g.x0)
    · exact ⟨_,hm g.x0 true ⟨mem_x0 h,hf⟩⟩
    · exact ⟨_,hm g.x0 false ⟨mem_x0 h,by simpa using hf⟩⟩
  constructor
  · intro hno
    obtain ⟨p,hp⟩ := ((hc true).union (hc false)).exists_isGreatest hn
    have hl : ∀ y s, g.AdmT y s → g.pay η y s < p := by
      intro y s hy
      refine lt_of_le_of_ne (hp.2 (hm y s hy)) fun he => hno ⟨s,y,hy,fun z r hz => ?_⟩
      rw [he]
      exact hp.2 (hm z r hz)
    rcases hp.1 with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · exact ⟨true,t,ht,hl⟩
    · exact ⟨false,t,ht,hl⟩
  · rintro ⟨r,t,ht,hg⟩ ⟨s,x,ho⟩
    exact not_lt.mpr (plot_upper hS ho ht) (hg x s ho.1)

/-- Damage limits are squeezed between the two one-sided bounds. -/
lemma plot_squeeze (h : g.Regular) {r : Bool} {t : ℝ × ℝ} (ht : t ∈ closure (g.PlotT r)) :
    (∀ w, w < g.D.war r (g.res t.1) → g.G w ≤ t.2) ∧
    (∀ w, g.D.war r (g.res t.1) < w → t.2 ≤ g.G w) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hf : Tendsto Prod.fst (𝓝[g.PlotT r] t) (𝓝[Icc 0 g.x0] t.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
      (eventually_mem_nhdsWithin).mono fun _ hy => hy.1.1⟩
  have hc : Tendsto (fun p : ℝ × ℝ => g.D.war r (g.res p.1)) (𝓝[g.PlotT r] t)
      (𝓝 (g.D.war r (g.res t.1))) :=
    (((res_cont h) _ (plot_fst ht)).tendsto.comp hf).sub tendsto_const_nhds
  have hs : Tendsto Prod.snd (𝓝[g.PlotT r] t) (𝓝 t.2) :=
    (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  constructor
  · intro w hw
    refine ge_of_tendsto hs ?_
    filter_upwards [hc.eventually (lt_mem_nhds hw), eventually_mem_nhdsWithin] with y hy hy'
    rw [hy'.2]
    exact h.G_mono hy.le
  · intro w hw
    refine le_of_tendsto hs ?_
    filter_upwards [hc.eventually (gt_mem_nhds hw), eventually_mem_nhdsWithin] with y hy hy'
    rw [hy'.2]
    exact h.G_mono hy.le

/-- Exact nature of an obstruction. At an admitted action the limit is the
    lower side of an upward jump. At an excluded action it is the right-hand
    damage limit of strict defaults, and default must cost more today. -/
theorem plot_obstruction (h : g.Regular) {η : ℝ} (he : 0 ≤ η) {r : Bool} {t : ℝ × ℝ}
    (ht : t ∈ closure (g.PlotT r)) (hg : g.PlotGap η r t) :
    (g.AdmT t.1 r ∧ t.2 < g.harm t.1 r ∧
      ∀ w, w < g.D.war r (g.res t.1) → g.G w ≤ t.2) ∨
    (r = false ∧ g.D.κ < g.D.φ0 ∧ t.1 ∈ g.ET ∧ g.harm t.1 false ≤ t.2 ∧
      ∀ w, g.D.war false (g.res t.1) < w → t.2 ≤ g.G w) := by
  by_cases ha : g.AdmT t.1 r
  · refine Or.inl ⟨ha,?_,(plot_squeeze h ht).1⟩
    have hp := hg _ _ ha
    unfold pay PlotPay at hp
    exact lt_of_not_ge fun hn => by linarith [mul_le_mul_of_nonneg_left hn he]
  cases r
  · have hcl : t.1 ∈ closure g.DT :=
      continuous_fst.continuousWithinAt.mem_closure ht (fun _ hy => hy.1)
    have hr : g.Adm t.1 true := by
      refine ⟨plot_fst ht,?_⟩
      by_contra hh
      exact ha ⟨plot_fst ht,hh⟩
    have hk : g.D.κ < g.D.φ0 := by
      rcases lt_trichotomy g.D.κ g.D.φ0 with hlt | eq | hgt
      · exact hlt
      · obtain ⟨x,hx⟩ := dt_ex_of_close hcl
        exact absurd (equal_cost_repay_T h eq.symm hr hx.1).2 (dt_miss hx)
      · have hh : g.harm t.1 true ≤ t.2 := (plot_squeeze h ht).1 _ (by
          simp only [Debtor.war, Debtor.now, ite_true, Bool.false_eq_true, ite_false]; linarith)
        have hp := hg _ true hr
        simp only [pay, PlotPay, claim, ite_true, Bool.false_eq_true, ite_false] at hp
        linarith [mul_le_mul_of_nonneg_left hh he,h.L_nonneg]
    refine Or.inr ⟨rfl,hk,⟨hr,hcl⟩,?_,(plot_squeeze h ht).2⟩
    refine ContinuousWithinAt.closure_le ht continuousWithinAt_const continuous_snd.continuousWithinAt ?_
    rintro y ⟨hy,hey⟩
    rw [hey]
    exact h.G_mono (war_mono (rd_strict_res h hk hr hy).le)
  · have hc : t.1 ∈ closure {x | g.Adm x true} :=
      continuous_fst.continuousWithinAt.mem_closure ht (fun _ hy => hy.1)
    exact absurd ((repay_compact h).isClosed.closure_subset hc) ha

end QR01.Game

namespace QR01.World

theorem no_optT_plot {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf) (η : ℝ) :
    (¬∃ r q p x z, W.OptT η q p x z r) ↔
      ∃ r t, t ∈ closure ((game W xf).PlotT r) ∧ (game W xf).PlotGap η r t := by
  rw [existsT_iff h]
  exact Game.no_optT_plot (game_regular h) (surplus_cont h) η

end QR01.World
