import QR02SwitchBase
import QR02World
/-!
# The free-repayment branch gets a sharper bound under priority

The intermediate point is adapted from Q-R01 Controls.tie_no_default.
A constant-surplus stretch on declining revenue forces zero purchases.
-/
open Set
namespace QR01
namespace Game
variable {g : Game}

theorem priority_later_D (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    (h0 : g.D.Best true (g.res g.x0)) {x : ℝ} (a : g.AdmT x false) :
    ∃ y, g.AdmT y false ∧ x < y ∧ g.ρ y < g.ρ x := by
  obtain ⟨hx, hb⟩ := a
  simp only [Bool.false_eq_true, ite_false] at hb
  have hD := admT_adm h (g := g) (x := x) (r := false) ⟨hx, by simpa using hb⟩
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have hxl : x < g.x0 := lt_of_le_of_ne hx.2 fun e => hb (by rw [e]; exact h0)
  have hm : g.res g.x0 < g.res x := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · exact hb (by rw [e]; exact h0)
    · exact (Debtor.best_strict h.debtor hr hD.2 e).2 h0
  -- the first later quantity at which the debtor is willing to repay
  have hK : IsCompact ({y | g.Adm y true} ∩ Icc x g.x0) := (repay_compact h).inter isCompact_Icc
  obtain ⟨z, ⟨hz, hzI⟩, hmin⟩ := hK.exists_isMinOn ⟨g.x0, ⟨mem_x0 h, h0⟩, hx.2, le_rfl⟩ continuousOn_id
  have hz : g.Adm z true := hz
  have hxz : x < z := lt_of_le_of_ne hzI.1 fun e => hb (by rw [e]; exact hz.2)
  have hbelow : ∀ y, x ≤ y → y < z → ¬ g.D.Best true (g.res y) := fun y h1 h2 hy =>
    absurd (hmin (a := y) ⟨⟨⟨hx.1.trans h1, h2.le.trans hzI.2⟩, hy⟩, h1, h2.le.trans hzI.2⟩) (not_le.2 h2)
  have hrz : g.res z ≤ g.res x := by
    by_contra hc
    exact (Debtor.best_strict h.debtor hr hD.2 (not_le.1 hc)).2 hz.2
  -- a strict default with no more revenue at a larger quantity
  rcases hrz.eq_or_lt with e | hrz
  · exact False.elim (hb (by rw [← e]; exact hz.2))
  obtain ⟨m, hm⟩ : ∃ m, m = (g.res z + g.res x) / 2 := ⟨_, rfl⟩
  have hc : ContinuousOn g.res (Icc x z) := (res_cont h).mono (Icc_subset_Icc hx.1 hzI.2)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc' hzI.1 hc (show m ∈ Icc (g.res z) (g.res x) by
    rw [hm]; constructor <;> linarith)
  have hyx : x < y := lt_of_le_of_ne hy.1 fun e => by rw [← e, hm] at ey; linarith
  have hyz : y < z := lt_of_le_of_ne hy.2 fun e => by rw [e, hm] at ey; linarith
  have hyI : y ∈ Icc 0 g.x0 := ⟨hx.1.trans hy.1, hy.2.trans hzI.2⟩

  refine ⟨y,admD_eq.mpr ⟨hyI,hbelow y hy.1 hyz⟩,hyx,?_⟩
  unfold res at ey hm hrz
  linarith

theorem priority_later_tie (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    (h0 : g.D.Best true (g.res g.x0)) {η x : ℝ} (hη : 0 ≤ η) (ho : g.OptT η x false) :
    ∃ y, g.AdmT y false ∧ x < y ∧ g.ρ y < g.ρ x ∧ g.S y = g.S x ∧
      η * g.harm y false = η * g.harm x false := by
  obtain ⟨y,hy,hxy,hr⟩ := priority_later_D h hκ h0 ho.1
  have hw : g.harm y false ≤ g.harm x false :=
    h.G_mono (war_mono (by unfold res; linarith))
  have hp := ho.2 _ _ hy
  have hs := h.S_mono ho.1.1 hy.1 hxy.le
  have hm := mul_le_mul_of_nonneg_left hw hη
  unfold pay at hp
  exact ⟨y,hy,hxy,hr,by linarith,by linarith⟩

/-- Strictly increasing damage alone suffices. Neither continuity nor
    strictly increasing surplus is required. -/
theorem priority_strictG (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    (h0 : g.D.Best true (g.res g.x0)) (hg : StrictMono g.G)
    {η : ℝ} (hη : 0 < η) : ¬g.OutT η false := by
  rintro ⟨x,ho⟩
  obtain ⟨y,_,_,hr,_,he⟩ := priority_later_tie h hκ h0 hη.le ho
  have hh : g.harm y false < g.harm x false :=
    hg (by unfold Debtor.war res; linarith)
  exact (mul_lt_mul_of_pos_left hh hη).ne he

theorem priority_zero_R (h : g.Regular) (h0 : g.D.Best true (g.res g.x0)) :
    g.OutT 0 true := by
  refine ⟨g.x0,admR_eq.mpr ⟨mem_x0 h,h0⟩,fun y r hy => ?_⟩
  have hs := h.S_mono hy.1 (mem_x0 h) hy.1.2
  have hc := (claim_le h r).2
  simpa only [pay,show g.claim true = g.L by simp [claim],zero_mul,sub_zero] using
    (show g.S y + g.claim r - 0 * g.harm y r ≤ g.S g.x0 + g.claim true - 0 * g.harm g.x0 true by
      simpa [claim] using add_le_add hs hc)

theorem priority_strictG_no_change (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    (h0 : g.D.Best true (g.res g.x0)) (hg : StrictMono g.G)
    (r : Bool) : ¬Changes g.OnlyT 1 r := by
  have main : ∀ η, 0 ≤ η → ¬g.OnlyT η false := by
    intro η hη ho
    rcases hη.eq_or_lt with e|hp
    · subst η; exact ho.2 (priority_zero_R h h0)
    · exact priority_strictG h hκ h0 hg hp ho.1
  rintro ⟨η,hm,h00,ho⟩
  have o0 := ho 0 (by decide)
  have o1 := ho 1 (by decide)
  rw [ite_eq_left (by decide)] at o0
  rw [ite_eq_right (by decide)] at o1
  cases r
  · exact main _ h00 o0
  · exact main _ (h00.trans (hm 0 1 (by decide) (by decide)).le) o1

end Game
namespace World
variable {W : World} {pf xf zf : ℝ}

theorem zero_purchase_of_plateau (h : W.Regular pf xf zf) {x y : ℝ}
    (hx : x ∈ Icc 0 xf) (hy : y ∈ Icc 0 xf) (hxy : x < y)
    (hr : (W.game xf).ρ y < (W.game xf).ρ x)
    (hs : (W.game xf).S y = (W.game xf).S x) : W.bought x = 0 := by
  have hp : W.price y < W.price x := by
    refine lt_of_le_of_ne (price_anti h hx hy hxy.le) ?_
    intro e
    change W.price y * y - W.C y < W.price x * x - W.C x at hr
    rw [← e] at hr
    have h1 := profit_mono h hx.1 hxy.le hy.2
    have h2 := mul_le_mul_of_nonneg_right (price_ge h hy) (sub_nonneg.mpr hxy.le)
    linarith
  have hbx := (price_spec h hx).2.1
  have hby := (price_spec h hy).2.1
  have hh := hby.2 _ hbx.1
  change W.B (W.bought y) - W.price y * W.bought y =
    W.B (W.bought x) - W.price x * W.bought x at hs
  refine hbx.1.eq_or_lt.elim Eq.symm ?_
  intro hp'
  nlinarith only [hs,hh,mul_pos (sub_pos.mpr hp) hp']

/-- If priority allows an optimal default despite free repayment, the importer
    purchases zero at that point. This is a primitive-market restriction. -/
theorem priority_D_zero_purchase (h : W.Regular pf xf zf)
    (hk : W.D.κ < W.D.φ0) (hf : W.Free pf xf true)
    {η x : ℝ} (he : 0 ≤ η) (ho : (W.game xf).OptT η x false) : W.bought x = 0 := by
  obtain ⟨y,hy,hxy,hr,hs,_⟩ := Game.priority_later_tie (game_regular h) hk
    ((free_iff h true).mpr hf) he ho
  exact zero_purchase_of_plateau h ho.1.1 hy.1 hxy hr hs

/-- The eliminated boundary can no longer generate R,D,R. Even weakly
    increasing, discontinuous damage and zero debt exposure are permitted. -/
theorem noReturnT_freeRepay (h : W.Regular pf xf zf) (hk : W.D.κ < W.D.φ0)
    (hf : W.Free pf xf true) : ¬ Changes W.OnlyT 1 false ∧ ¬ Changes W.OnlyT 2 true := by
  have main : ¬ Changes W.OnlyT 1 false := by
    rw [changesT_iff h]
    rintro ⟨η,hm,h0,ho⟩
    have o0 := ho 0 (by decide)
    have o1 := (ho 1 (by decide)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    obtain ⟨x,hx⟩ := o0.1
    obtain ⟨y,hy⟩ := o1
    have hxp := priority_D_zero_purchase h hk hf h0 hx
    have hs : (W.game xf).S x ≤ (W.game xf).S y := by
      change W.B (W.bought x) - W.price x * W.bought x ≤
        W.B (W.bought y) - W.price y * W.bought y
      rw [hxp,mul_zero,sub_zero]
      simpa only [mul_zero,sub_zero] using (price_spec h hy.1.1).2.1.2 0 le_rfl
    have hh := Game.priority_harm_antitone (hm 0 1 (by decide) (by decide)) hx hy
    have hm' := mul_le_mul_of_nonneg_left hh h0
    have hl := (game_regular h).L_nonneg
    apply o0.2
    refine ⟨y,hy.1,fun z r hz => (hx.2 z r hz).trans ?_⟩
    simp only [Game.pay,Game.claim,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    simp only [Bool.not_false] at hm'
    linarith
  exact ⟨main,fun hc => main hc.tail⟩

theorem priority_bounds (h : W.Regular pf xf zf) :
    (W.D.φ0 < W.D.κ → W.Free pf xf true → ¬ Changes W.OnlyT 1 false ∧ ¬ Changes W.OnlyT 2 true) ∧
    (W.D.φ0 < W.D.κ → ¬W.Free pf xf true → ¬ Changes W.OnlyT 2 true ∧ ¬ Changes W.OnlyT 3 false) ∧
    (W.D.κ = W.D.φ0 → ∀ r, ¬ Changes W.OnlyT 1 r) ∧
    (W.D.κ < W.D.φ0 → W.Free pf xf true → ¬ Changes W.OnlyT 1 false ∧ ¬ Changes W.OnlyT 2 true) ∧
    (W.D.κ < W.D.φ0 → W.Free pf xf true → StrictMono W.G → ∀ r, ¬ Changes W.OnlyT 1 r) ∧
    (¬W.Free pf xf true → pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ →
       ¬ Changes W.OnlyT 1 false ∧ ¬ Changes W.OnlyT 2 true) := by
  refine ⟨?_,?_,?_,noReturnT_freeRepay h,?_,?_⟩
  all_goals simp only [changesT_iff h, ← free_iff h]
  · exact Game.priority_front_R (game_regular h)
  · exact Game.priority_interval (game_regular h)
  · exact Game.priority_equal (game_regular h)
  · exact Game.priority_strictG_no_change (game_regular h)
  · intro hf hρ
    apply Game.priority_small (game_regular h) hf
    change W.price xf * xf - W.C xf ≤ _
    rwa [price_free h]

end World
end QR01
