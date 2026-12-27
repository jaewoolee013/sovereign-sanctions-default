import QR02IslandsSharp

/-! Left-continuity suffices for the interval theorem. The missing slope
must be evaluated at the right limit rather than the point value. -/
open Set QR02.Existence Filter Topology
namespace QR01.Game

variable {g : Game}

lemma lower_closed_left (h : g.Regular)
    (hc : ∀ w, ContinuousWithinAt g.G (Iio w) w) {r : Bool} {t : ℝ × ℝ}
    (ht : t ∈ closure (g.PlotT r)) : g.harm t.1 r ≤ t.2 := by
  let w := g.D.war r (g.res t.1)
  have hw : w ∈ closure (Iio w) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
  exact ContinuousWithinAt.closure_le hw (hc w) continuousWithinAt_const (plot_squeeze h ht).1

lemma repay_max_left (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hc : ∀ w, ContinuousWithinAt g.G (Iio w) w)
    {η : ℝ} (he : 0 ≤ η) (hr : ∃ x, g.Adm x true) :
    ∃ x, g.Adm x true ∧ ∀ y, g.Adm y true → g.pay η y true ≤ g.pay η x true := by
  obtain ⟨x,hx⟩ := hr
  have hh : ∀ y, g.Adm y true → (y,g.harm y true) ∈ closure (g.PlotT true) :=
    fun y hy => subset_closure (s := g.PlotT true) ⟨hy,rfl⟩
  obtain ⟨t,ht,hm⟩ := (plot_compact h true).exists_isMaxOn ⟨_,hh x hx⟩ (plot_cont hS η true)
  have hr' : t.1 ∈ closure {y | g.Adm y true} :=
    continuous_fst.continuousWithinAt.mem_closure ht (fun _ hy => hy.1)
  refine ⟨t.1,(repay_compact h).isClosed.closure_subset hr',fun y hy => ?_⟩
  exact (hm (hh y hy)).trans
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (lower_closed_left h hc ht) he))

lemma edge_in_plot (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    {b : ℝ} (hb : b ∈ g.ET) : (b,g.edgeLevel b) ∈ closure (g.PlotT false) := by
  have hi : g.DT ⊆ Prod.fst '' closure (g.PlotT false) :=
    fun x hx => ⟨(x,g.harm x false),subset_closure (s := g.PlotT false) ⟨hx,rfl⟩,rfl⟩
  have hc : IsClosed (Prod.fst '' closure (g.PlotT false)) :=
    ((plot_compact h false).image continuous_fst).isClosed
  have hm : b ∈ Prod.fst '' closure (g.PlotT false) := closure_minimal hi hc hb.2
  obtain ⟨t,ht,hy⟩ := hm
  subst b
  have he := level_edge h ht hk hb (plot_squeeze h ht).2
  rw [he]
  exact ht

/-- Under left-continuity there is a single explicit candidate shadow line. -/
theorem no_opt_left (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hc : ∀ w, ContinuousWithinAt g.G (Iio w) w) {η : ℝ} (he : 0 ≤ η) :
    ¬g.ExistsT η ↔ g.D.κ < g.D.φ0 ∧ ∃ b, g.BorderT b ∧
      g.PlotGap η false (b,g.edgeLevel b) := by
  rw [no_optT_plot h hS]
  constructor
  · rintro ⟨r,t,ht,hg⟩
    rcases plot_obstruction h he ht hg with ⟨_,hl,_⟩|⟨rfl,hk,hh,_,hu⟩
    · exact absurd (lower_closed_left h hc ht) hl.not_ge
    obtain ⟨b,hb⟩ := (borderT_iff_nonempty h).mpr ⟨⟨_,hh.1⟩,dt_ex_of_close hh.2⟩
    have hs := (borderT_last h b).mp hb
    have eq : t.2 = g.edgeLevel b := by
      rw [← level_edge h ht hk hh hu]
      unfold edgeLevel
      rw [et_same_res h hh hs.1]
    refine ⟨hk,b,hb,shift_gap eq ?_ hg⟩
    exact add_le_add (h.S_mono hh.1.1 hs.1.1.1 (hs.2 hh)) le_rfl
  · rintro ⟨hk,b,hb,hg⟩
    exact ⟨false,_,edge_in_plot h hk ((borderT_last h b).mp hb).1,hg⟩

lemma edge_harm (h : g.Regular) (hk : g.D.κ < g.D.φ0) {b x : ℝ}
    (hb : b ∈ g.ET) (hx : g.AdmT x false) : g.edgeLevel b ≤ g.harm x false := by
  have hw : g.D.war false (g.res b) < g.D.war false (g.res x) :=
    sub_lt_sub_right (rd_strict_res h hk hb.1 hx) _
  exact (plot_squeeze h (edge_in_plot h hk hb)).2 _ hw

theorem missing_right_left (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hc : ∀ w, ContinuousWithinAt g.G (Iio w) w) {η : ℝ} (hn : η ∈ g.MissingT) :
    ∃ u ∈ g.MissingT, η < u := by
  obtain ⟨hk,b,hb,hg⟩ := (no_opt_left h hS hc hn.1).mp hn.2
  have hr := ((borderT_last h b).mp hb).1
  obtain ⟨z,hz,hm⟩ := repay_max_left h hS hc hn.1 ⟨b,hr.1⟩
  have hp := hg z true hz
  let v := g.edgeLevel b - g.G (g.D.war true g.D.y0)
  let t := (b,g.edgeLevel b)
  have ha : ContinuousAt (fun u : ℝ => (u-η)*v) η := by fun_prop
  have h0 : (η-η)*v < g.PlotPay η false t - g.pay η z true := by
    rw [sub_self,zero_mul]
    exact sub_pos.mpr hp
  have ev := (ha.eventually (gt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Ioi η))
  obtain ⟨u,hu,hu'⟩ := (ev.and self_mem_nhdsWithin).exists
  change η < u at hu'
  have hpos := hn.1.trans hu'.le
  refine ⟨u,⟨hpos,(no_opt_left h hS hc hpos).mpr ⟨hk,b,hb,?_⟩⟩,hu'⟩
  intro x r hx
  cases r
  · have h1 := hg x false hx
    have h2 := edge_harm h hk hr hx
    simp only [PlotPay,pay] at h1 ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr h2)]
  · have hm' := hm x hx
    have hl : g.G (g.D.war true g.D.y0) ≤ g.harm x true :=
      h.G_mono (war_mono (le_add_of_nonneg_right (h.ρ_nonneg _ hx.1)))
    change (u-η)*v < g.PlotPay η false t - g.pay η z true at hu
    simp only [v,t,pay,PlotPay] at hu hm' ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hl)]

theorem shapes_left (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hc : ∀ w, ContinuousWithinAt g.G (Iio w) w) : Shapes g.MissingT := by
  refine shapes_of_interval (fun _ hx => lt_of_le_of_ne hx.1 fun e => hx.2 (e ▸ existsT_zero h))
    ?_ (fun _ hx => missing_right_left h hS hc hx)
  intro l hl u hu m a b
  obtain ⟨hk,x,hx,hg⟩ := (no_opt_left h hS hc hl.1).mp hl.2
  obtain ⟨_,y,hy,hh⟩ := (no_opt_left h hS hc hu.1).mp hu.2
  have he := ((borderT_last h x).mp hx).unique ((borderT_last h y).mp hy)
  subst y
  exact ⟨hl.1.trans a,(no_opt_left h hS hc (hl.1.trans a)).mpr
    ⟨hk,x,hx,interpolate_gap a b hg hh⟩⟩

end QR01.Game

namespace QR01.World
variable {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
include h

theorem no_opt_left (hc : ∀ w, ContinuousWithinAt W.G (Iio w) w) {η : ℝ} (he : 0 ≤ η) :
    (¬∃ r q p x z, W.OptT η q p x z r) ↔ W.D.κ < W.D.φ0 ∧
    ∃ b, (game W xf).BorderT b ∧
      (game W xf).PlotGap η false (b,(game W xf).edgeLevel b) := by
  rw [existsT_iff h]
  exact Game.no_opt_left (game_regular h) (surplus_cont h) hc he

theorem shapes_left (hc : ∀ w, ContinuousWithinAt W.G (Iio w) w) : Shapes W.MissingT := by
  rw [missingT_reduce h]
  exact Game.shapes_left (game_regular h) (surplus_cont h) hc
end QR01.World
