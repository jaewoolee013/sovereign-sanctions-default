import QR02SwitchWeak

/-! Limits on switching when repayment produces no debt receipt. -/
noncomputable section
open Set
namespace QR01
namespace Game
variable {g : Game}

/-- A zero receipt rules out onset from R to D when free default is
    strict and default is more expensive. No assumption on curvature. -/
theorem no_onset_zero (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    (hf : ¬g.D.Best true (g.res g.x0)) (hl : g.L = 0) :
    ¬Changes g.OnlyT 1 true ∧ ¬Changes g.OnlyT 2 false := by
  have main : ¬Changes g.OnlyT 1 true := by
    rintro ⟨η,hm,hn,ho⟩
    have o₀ := ho 0 (by decide)
    have o₁ := (ho 1 (by decide)).1
    rw [ite_eq_left (by decide)] at o₀
    rw [ite_eq_right (by decide)] at o₁
    obtain ⟨x,hx⟩ := o₀.1
    obtain ⟨y,hy⟩ := o₁
    have hy' : g.OptT (η 1) y false := hy
    have hw := harm_strictT (hm 0 1 (by decide) (by decide)) o₀ hx hy
    have hc : g.ρ y < g.ρ x + (g.D.φ0-g.D.κ) := by
      by_contra! hc
      apply hw.not_ge
      apply h.G_mono
      simp only [Debtor.war,Debtor.now,res,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      linarith
    obtain ⟨z,hz,hxz,hz'⟩ : ∃ z, g.AdmT z false ∧ x ≤ z ∧
        g.ρ z ≤ g.ρ x + (g.D.φ0-g.D.κ) := by
      rcases le_total (g.ρ g.x0) (g.ρ x + (g.D.φ0-g.D.κ)) with ht|ht
      · exact ⟨g.x0,admD_eq.mpr ⟨mem_x0 h,hf⟩,hx.1.1.2,ht⟩
      obtain ⟨z,hz,he⟩ := intermediate_value_Icc hx.1.1.2
        (h.ρ_cont.mono (Icc_subset_Icc_left hx.1.1.1))
        (show g.ρ x + (g.D.φ0-g.D.κ) ∈ Icc (g.ρ x) (g.ρ g.x0) from ⟨by linarith,ht⟩)
      exact ⟨z,strictD_of_higher h hk ⟨hx.1.1.1.trans hz.1,hz.2⟩ hy'.1 (by rwa [he]),hz.1,he.le⟩
    have hs := h.S_mono hx.1.1 hz.1 hxz
    have hh : g.harm z false ≤ g.harm x true := by
      apply h.G_mono
      simp only [Debtor.war,Debtor.now,res,Bool.false_eq_true,ite_false,ite_true]
      linarith
    have hs' := strictly_betterT o₀ hx (y := z) hz
    simp only [pay,claim,hl,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at hs'
    linarith [mul_le_mul_of_nonneg_left hh hn]
  exact ⟨main,fun he => main he.tail⟩

/-- Small free revenue and no debt receipt imply the absence of sole repayment against
    free default at every nonnegative weight, including zero. -/
theorem zero_small (h : g.Regular) (hf : ¬g.D.Best true (g.res g.x0))
    (hl : g.L = 0) (hs : g.ρ g.x0 ≤ g.D.φ0 - g.D.κ) {η : ℝ} (he : 0 ≤ η) :
    ¬ g.OnlyT η true := by
  rintro ⟨⟨x,hx⟩,hn⟩
  have hh : g.harm g.x0 false ≤ g.harm x true := by
    apply h.G_mono
    simp only [Debtor.war,Debtor.now,res,Bool.false_eq_true,ite_false,ite_true]
    linarith [h.ρ_nonneg x hx.1.1]
  refine hn ⟨g.x0,admD_eq.mpr ⟨mem_x0 h,hf⟩,fun y s hy => (hx.2 y s hy).trans ?_⟩
  simp only [pay,claim,hl,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
  linarith [mul_le_mul_of_nonneg_left hh he,h.S_mono hx.1.1 (mem_x0 h) hx.1.1.2]

end Game

namespace World
variable {W : World} {pf xf zf : ℝ}

theorem zero_claims (h : W.Regular pf xf zf) (hk : W.D.κ < W.D.φ0)
    (hf : ¬W.Free pf xf true) (hl : W.claims = 0) :
    (¬Changes W.OnlyT 1 true ∧ ¬Changes W.OnlyT 2 false) ∧
    (pf*xf-W.C xf ≤ W.D.φ0-W.D.κ → ∀ η, 0 ≤ η → ¬W.OnlyT η true) := by
  have hf' : ¬(W.game xf).D.Best true ((W.game xf).res (W.game xf).x0) :=
    fun hv => hf ((free_iff h true).mp hv)
  simp only [changesT_iff h,onlyT_iff h]
  refine ⟨Game.no_onset_zero (game_regular h) hk hf' hl, ?_⟩
  intro hs η hη
  apply Game.zero_small (game_regular h) hf' hl _ hη
  change W.price xf*xf-W.C xf ≤ _
  rwa [price_free h]

end World

namespace Lin

def below : Lin := ⟨12,6,38,-37,1,27,15,1/2,8/17⟩

lemma below_ok : below.Ok := by constructor <;> norm_num [below]
lemma below_back : Back below 3 := by
  refine ⟨below_ok,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [below]

theorem below_both_exact :
    ∃ (W : World) (pf xf zf : ℝ), W.Natural pf xf zf ∧ pf * xf - W.C xf < W.D.φ0 - W.D.κ ∧
      W.JointExact pf xf zf 1 true := by
  have hw : Changes below.world.Only 1 true := by
    apply changes_one (a := 0) (b := 1) le_rfl (by norm_num)
    · exact (below_back.repay_iff le_rfl).mpr (by norm_num [Back.best,Back.other,below])
    · exact (below_back.default_iff zero_le_one).mpr (by norm_num [Back.best,Back.other,below])
  have hm := natural below_back (by norm_num [below]) (by norm_num [below])
  obtain ⟨_,_,h,hj⟩ := natural_joint below_ok hm hw
  have hh : (below.A - below.cap) * below.cap - below.world.C below.cap <
      below.world.D.φ0 - below.world.D.κ := by norm_num [below,world,debtor]
  refine ⟨_,_,_,_,h,hh,hj.exact_of ?_ ?_⟩
  · exact (World.no_reversal_primitive h.regular h.free hh.le).1
  · exact ((World.priority_bounds h.regular).2.2.2.2.2 h.free hh.le).1

end Lin
end QR01
