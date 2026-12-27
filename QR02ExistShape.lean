import QR02Exist
import QR02World

/-! Exact shape of the set of weights without an optimal policy. -/
open Set Filter Topology
namespace QR02.Existence

/-- The lower endpoint may be included if positive. A finite upper endpoint is excluded. -/
def Shapes (s : Set ℝ) : Prop :=
  s = ∅ ∨ ∃ a : ℝ, 0 ≤ a ∧ (s = Ioi a ∨ (0 < a ∧ s = Ici a) ∨
    ∃ b : ℝ, a < b ∧ (s = Ioo a b ∨ (0 < a ∧ s = Ico a b)))

theorem shapes_of_interval {s : Set ℝ} (hp : ∀ x ∈ s, 0 < x)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ∀ z, x ≤ z → z ≤ y → z ∈ s)
    (hr : ∀ x ∈ s, ∃ y ∈ s, x < y) : Shapes s := by
  rcases s.eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  have hl : 0 ∈ lowerBounds s := fun x hx => (hp x hx).le
  have h0 := le_csInf hn hl
  have hmin : ∀ x ∈ s, sInf s ≤ x := fun _ hx => csInf_le ⟨0,hl⟩ hx
  have mid : ∀ z, sInf s < z → (∃ y ∈ s, z < y) → z ∈ s := by
    rintro z hz ⟨y,hy,hzy⟩
    obtain ⟨x,hx,hxz⟩ := exists_lt_of_csInf_lt hn hz
    exact hi x hx y hy z hxz.le hzy.le
  refine Or.inr ⟨sInf s, h0, ?_⟩
  by_cases hb : BddAbove s
  · have hmax : ∀ x ∈ s, x < sSup s := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := hr x hx
      exact hxy.trans_le (le_csSup hb hy)
    obtain ⟨u,hu⟩ := hn
    refine Or.inr (Or.inr ⟨sSup s,(hmin u hu).trans_lt (hmax u hu),?_⟩)
    by_cases ha : sInf s ∈ s
    · refine Or.inr ⟨hp _ ha,Set.Subset.antisymm (fun x hx => ⟨hmin x hx,hmax x hx⟩) ?_⟩
      intro z hz
      rcases hz.1.eq_or_lt with eq | ht
      · exact eq ▸ ha
      · exact mid z ht (exists_lt_of_lt_csSup ⟨u,hu⟩ hz.2)
    · refine Or.inl (Set.Subset.antisymm ?_ ?_)
      · intro x hx
        exact ⟨lt_of_le_of_ne (hmin x hx) (fun eq => ha (eq.symm ▸ hx)), hmax x hx⟩
      · exact fun z hz => mid z hz.1 (exists_lt_of_lt_csSup ⟨u,hu⟩ hz.2)
  · have ha' := not_bddAbove_iff.mp hb
    by_cases ha : sInf s ∈ s
    · refine Or.inr (Or.inl ⟨hp _ ha,Set.Subset.antisymm hmin ?_⟩)
      intro z hz
      rcases (show sInf s ≤ z from hz).eq_or_lt with eq | ht
      · exact eq ▸ ha
      · exact mid z ht (ha' z)
    · refine Or.inl (Set.Subset.antisymm ?_ ?_)
      · exact fun x hx => lt_of_le_of_ne (hmin x hx) (fun eq => ha (eq.symm ▸ hx))
      · exact fun z hz => mid z hz (ha' z)

end QR02.Existence

namespace QR01.Game
open QR02.Existence

def MissingT (g : Game) : Set ℝ := {η | 0 ≤ η ∧ ¬g.ExistsT η}

variable {g : Game}

/-- No continuity assumption is used at weight zero. Choose the largest
    repayment quantity if it beats the free default, and vice versa. -/
theorem existsT_zero (h : g.Regular) : g.ExistsT 0 := by
  have hm : ∀ {x y : ℝ} {r s : Bool}, x ∈ Icc 0 g.x0 → y ∈ Icc 0 g.x0 →
      x ≤ y → g.claim r ≤ g.claim s → g.pay 0 x r ≤ g.pay 0 y s := by
    intro x y r s hx hy hxy hc
    simp only [pay,zero_mul,sub_zero]
    exact add_le_add (h.S_mono hx hy hxy) hc
  by_cases hf : g.D.Best true (g.res g.x0)
  · refine ⟨true,g.x0,⟨mem_x0 h,hf⟩,fun y s hy => hm hy.1 (mem_x0 h) hy.1.2 ?_⟩
    cases s
    · exact h.L_nonneg
    · exact le_rfl
  have hdf : g.AdmT g.x0 false := ⟨mem_x0 h,by simpa using hf⟩
  by_cases hr : ∃ x, g.Adm x true
  · obtain ⟨b,hb⟩ := (repay_compact h).exists_isGreatest hr
    rcases le_total (g.pay 0 g.x0 false) (g.pay 0 b true) with h1 | h2
    · refine ⟨true,b,hb.1,fun y s hy => ?_⟩
      cases s
      · exact le_trans (hm hy.1 (mem_x0 h) hy.1.2 le_rfl) h1
      · exact hm hy.1 hb.1.1 (hb.2 hy) le_rfl
    · refine ⟨false,g.x0,hdf,fun y s hy => ?_⟩
      cases s
      · exact hm hy.1 (mem_x0 h) hy.1.2 le_rfl
      · exact le_trans (hm hy.1 hb.1.1 (hb.2 hy) le_rfl) h2
  · refine ⟨false,g.x0,hdf,fun y s hy => ?_⟩
    cases s
    · exact hm hy.1 (mem_x0 h) hy.1.2 le_rfl
    · exact absurd ⟨y,hy⟩ hr

lemma gapT_default_later (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    {η b : ℝ} (hb : g.BorderT b) (hg : g.GapT η b) {u : ℝ} (hu : η ≤ u)
    {x : ℝ} (hx : g.AdmT x false) : g.pay u x false < g.pay u b false := by
  have hr := ((borderT_last h b).mp hb).1.1
  have hh : g.harm b false ≤ g.harm x false := h.G_mono (war_mono (rd_strict_res h hk hr hx).le)
  have hp := (g.gapT_pay η b).mp hg x false hx
  unfold pay at hp ⊢
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]

/-- Compactness of repayments supplies a strictly positive uniform margin at a
    missing optimum. Strict default inequalities persist for all larger weights. -/
theorem missingT_right (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η : ℝ} (hn : η ∈ g.MissingT) :
    ∃ u ∈ g.MissingT, η < u := by
  obtain ⟨hk,b,hb,hg⟩ := (no_optT_iff h hS hG hn.1).mp hn.2
  have hr := ((borderT_last h b).mp hb).1.1
  obtain ⟨z,hz,hm⟩ := (repay_compact h).exists_isMaxOn ⟨b,hr⟩
    ((pay_cont h hS hG η true).mono fun _ hy => hy.1)
  have hp := (g.gapT_pay η b).mp hg z true hz
  let v := g.harm b false - g.G (g.D.war true g.D.y0)
  have hc : ContinuousAt (fun t : ℝ => (t-η)*v) η := by fun_prop
  have h0 : (η-η)*v < g.pay η b false - g.pay η z true := by linarith
  have ev := (hc.eventually (gt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Ioi η))
  obtain ⟨u,hu,hu'⟩ := (ev.and self_mem_nhdsWithin).exists
  change η < u at hu'
  have hpos := hn.1.trans hu'.le
  refine ⟨u,⟨hpos,(no_optT_iff h hS hG hpos).mpr ⟨hk,b,hb,(g.gapT_pay u b).mpr ?_⟩⟩,hu'⟩
  intro x r hx
  cases r
  · exact gapT_default_later h hk hb hg hu'.le hx
  · have hm' : g.pay η x true ≤ g.pay η z true := hm hx
    have hl : g.G (g.D.war true g.D.y0) ≤ g.harm x true :=
      h.G_mono (war_mono (le_add_of_nonneg_right (h.ρ_nonneg _ hx.1)))
    change (u-η)*v < g.pay η b false - g.pay η z true at hu
    unfold v pay at hu
    unfold pay at hm' ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hl)]

theorem missingT_shapes (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) : Shapes g.MissingT := by
  apply shapes_of_interval
  · exact fun _ hx => lt_of_le_of_ne hx.1 fun e => hx.2 (e ▸ existsT_zero h)
  · exact fun _ hx _ hy _ hl hu => ⟨hx.1.trans hl,missingT_interval h hS hG hx.1 hl hu hx.2 hy.2⟩
  · exact fun _ hx => missingT_right h hS hG hx

/-- Conditional on a nonempty gap, boundedness is equivalent to the existence
    of a repayment whose damage is strictly below the shadow default. -/
theorem missingT_bdd_iff (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hn : g.MissingT.Nonempty) {b : ℝ} (hb : g.BorderT b) :
    BddAbove g.MissingT ↔ ∃ x, g.Adm x true ∧ g.harm x true < g.harm b false := by
  obtain ⟨η,hη⟩ := hn
  constructor
  · rintro ⟨u,hu⟩
    by_contra hno
    have hμ : η < u+1 := (hu hη).trans_lt (by linarith)
    have hpos := hη.1.trans hμ.le
    obtain ⟨hk,z,hz,hg⟩ := (no_optT_iff h hS hG hη.1).mp hη.2
    have eq := ((borderT_last h b).mp hb).unique ((borderT_last h z).mp hz)
    subst z
    have miss : u+1 ∈ g.MissingT := by
      refine ⟨hpos,(no_optT_iff h hS hG hpos).mpr ⟨hk,b,hb,(g.gapT_pay _ _).mpr ?_⟩⟩
      intro x r hx
      cases r
      · exact gapT_default_later h hk hb hg hμ.le hx
      · have hh : g.harm b false ≤ g.harm x true := le_of_not_gt fun ht => hno ⟨x,hx,ht⟩
        have hp := (g.gapT_pay η b).mp hg x true hx
        unfold pay at hp ⊢
        linarith [mul_nonneg (sub_nonneg.mpr hμ.le) (sub_nonneg.mpr hh)]
    have : u+1 ≤ u := hu miss
    linarith
  · rintro ⟨x,hx,hl⟩
    refine ⟨(g.S b - (g.S x + g.claim true)) / (g.harm b false - g.harm x true), ?_⟩
    intro μ hμ
    obtain ⟨_,z,hz,hg⟩ := (no_optT_iff h hS hG hμ.1).mp hμ.2
    have eq := ((borderT_last h b).mp hb).unique ((borderT_last h z).mp hz)
    subst z
    apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
    linarith [hg x true hx]

/-- At zero export revenue and with strictly increasing damage, the bound
    depends only on whether revenue at the border exceeds the cost difference. -/
theorem missingT_bdd_revenue (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hGs : StrictMono g.G) (h0 : g.ρ 0 = 0)
    (hn : g.MissingT.Nonempty) {b : ℝ} (hb : g.BorderT b) :
    BddAbove g.MissingT ↔ g.D.φ0 - g.D.κ < g.ρ b := by
  rw [missingT_bdd_iff h hS hG hn hb]
  constructor
  · rintro ⟨x,hx,hl⟩
    have hw := hGs.lt_iff_lt.mp hl
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_true, ite_false] at hw
    linarith [h.ρ_nonneg x hx.1]
  · intro ht
    obtain ⟨η,hη⟩ := hn
    have hk := ((no_optT_iff h hS hG hη.1).mp hη.2).1
    have hr : g.Adm 0 true := by
      have hi : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl,h.x0_nonneg⟩
      refine ⟨hi,?_⟩
      by_contra hh
      have hd : (0:ℝ) ∈ g.DT := ⟨hi,by simpa using hh⟩
      have hlt := rd_strict_res h hk ((borderT_last h b).mp hb).1.1 hd
      unfold res at hlt
      linarith [h.ρ_nonneg b ((borderT_last h b).mp hb).1.1.1]
    refine ⟨0,hr,hGs ?_⟩
    simp only [Debtor.war, Debtor.now, res, Bool.false_eq_true, ite_true, ite_false]
    linarith

end QR01.Game

namespace QR01.Game
variable {g : Game}

theorem missingT_claim_bound (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η b : ℝ} (he : η ∈ g.MissingT) (hb : g.BorderT b) :
    g.L < η * (g.harm b true - g.harm b false) := by
  obtain ⟨_,z,hz,hg⟩ := (no_optT_iff h hS hG he.1).mp he.2
  have eq := ((borderT_last h b).mp hb).unique ((borderT_last h z).mp hz)
  subst z
  have hm := hg b true ((borderT_last h b).mp hb).1.1
  simpa [claim] using hm

end QR01.Game

namespace QR01.World
open QR02.Existence

/-- Nonnegative weights at which no limit, equilibrium and response is optimal. -/
def MissingT (W : World) : Set ℝ := {η | 0 ≤ η ∧ ¬∃ r q p x z, W.OptT η q p x z r}

variable {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
include h

theorem missingT_reduce : W.MissingT = (game W xf).MissingT := by
  ext η
  simp only [MissingT, Game.MissingT, mem_ofPred_eq, existsT_iff h]

theorem existsT_zero : ∃ r q p x z, W.OptT 0 q p x z r :=
  (existsT_iff h 0).mpr (Game.existsT_zero (game_regular h))

theorem no_optT_iff (hG : Continuous W.G) {η : ℝ} (he : 0 ≤ η) :
    (¬∃ r q p x z, W.OptT η q p x z r) ↔ W.D.κ < W.D.φ0 ∧
      ∃ b, (game W xf).BorderT b ∧ (game W xf).GapT η b := by
  rw [existsT_iff h]
  exact Game.no_optT_iff (game_regular h) (surplus_cont h) hG he

theorem existsT_front (hG : Continuous W.G) (hk : W.D.φ0 ≤ W.D.κ)
    {η : ℝ} (he : 0 ≤ η) : ∃ r q p x z, W.OptT η q p x z r :=
  (existsT_iff h η).mpr (Game.existsT_front (game_regular h) (surplus_cont h) hG hk he)

theorem existsT_iff_border (hG : Continuous W.G) {η b : ℝ} (he : 0 ≤ η)
    (hb : (game W xf).BorderT b) :
    (∃ r q p x z, W.OptT η q p x z r) ↔
      ∃ r q p x z, W.PlayT q p x z r ∧
        W.welfare η (W.price b) b (W.bought b) false ≤ W.welfare η p x z r := by
  rw [existsT_iff h, Game.existsT_iff_border (game_regular h) (surplus_cont h) hG he hb]
  constructor
  · rintro ⟨x,r,hx,hle⟩
    exact ⟨r,x,_,x,_,playT_of_admT h hx,hle⟩
  · rintro ⟨r,q,p,x,z,hx,hle⟩
    rw [(playT_reduce h hx).2 η] at hle
    exact ⟨x,r,(playT_reduce h hx).1,hle⟩

theorem missingT_shapes (hG : Continuous W.G) : Shapes W.MissingT := by
  rw [missingT_reduce h]
  exact Game.missingT_shapes (game_regular h) (surplus_cont h) hG

theorem missingT_bdd_revenue (hG : Continuous W.G) (hGs : StrictMono W.G)
    (hn : W.MissingT.Nonempty) {b : ℝ} (hb : (game W xf).BorderT b) :
    BddAbove W.MissingT ↔ W.D.φ0 - W.D.κ < W.price b * b - W.C b := by
  rw [missingT_reduce h] at hn ⊢
  exact Game.missingT_bdd_revenue (game_regular h) (surplus_cont h) hG hGs
    (by show W.price 0 * 0 - W.C 0 = 0; rw [h.cost_zero]; ring) hn hb

theorem outT_top_iff {η : ℝ} (he : 0 ≤ η) (r : Bool) :
    (∃ q p x z, W.OptT η q p x z r) ↔
      (game W xf).ReachesT η r ∧ ((∃ y, (game W xf).AdmT y (!r)) →
        (game W xf).TopT η (!r) ≤ (game W xf).TopT η r) :=
  (outT_iff h η r).trans (Game.outT_top_iff (game_regular h) he r)

theorem fourT_iff (hG : Continuous W.G) {η : ℝ} (he : 0 ≤ η)
    (hr : ∃ x, (game W xf).Adm x true) (hd : (game W xf).DT.Nonempty) :
    let g := game W xf
    (W.OnlyT η true ↔ g.TopT η false ≤ g.TopT η true ∧
      (g.TopT η false < g.TopT η true ∨ ¬g.ReachesT η false)) ∧
    (W.OnlyT η false ↔ g.TopT η true < g.TopT η false ∧ g.ReachesT η false) ∧
    ((∃ q p x z, W.OptT η q p x z true) ∧ (∃ q p x z, W.OptT η q p x z false) ↔
      g.TopT η true = g.TopT η false ∧ g.ReachesT η false) ∧
    ((¬∃ r q p x z, W.OptT η q p x z r) ↔ g.TopT η true < g.TopT η false ∧ ¬g.ReachesT η false) := by
  dsimp only
  rw [onlyT_iff h, onlyT_iff h, existsT_iff h, outT_iff h, outT_iff h]
  exact Game.fourT_iff (game_regular h) (surplus_cont h) hG he hr hd

end QR01.World
