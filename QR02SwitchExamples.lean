import QR02SwitchSlope
import QR02SwitchTransfer
/-! Primitive-market sufficient conditions for the finite-word result. -/
open Set
namespace QR01
namespace World
variable {W : World} {pf xf zf : ℝ}

/-- Mirror refinements under the High and Low tests as stated for
    primitive markets. These tests use the negation of weak optimality. -/
theorem mirror_upperT (h : W.Regular pf xf zf) (hk : W.D.κ < W.D.φ0)
    (hf : ¬W.Free pf xf true) (hs : (W.game xf).Falling) :
    (¬ Changes W.OnlyT 4 false ∧ ¬ Changes W.OnlyT 3 true) ∧
    (¬ W.High pf xf → ¬ Changes W.OnlyT 2 false) ∧
    (¬ W.Low → ¬ Changes W.OnlyT 2 true) ∧
    (¬ W.High pf xf → ¬ W.Low → ¬ Changes W.OnlyT 1 false) := by
  have reg := game_regular h
  simp only [changesT_iff h]
  have e1 : (game W xf).res (game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
    show W.D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]
  have e2 : (game W xf).res 0 = W.D.y0 := by
    show W.D.y0 + (W.price 0 * 0 - W.C 0) = _
    rw [h.cost_zero]; ring
  have h0 : ¬(W.game xf).D.Best true ((W.game xf).res (W.game xf).x0) :=
    fun h' => hf ((free_iff h true).mp h')
  obtain ⟨f0,f1,f2,f3⟩ := Game.fallingT reg hs hk h0
  rw [e1] at f1 f3
  have fl := h.debtor.floor
  have hv : 0 ≤ pf * xf - W.C xf := by
    have := reg.ρ_nonneg _ (Game.mem_x0 reg)
    change 0 ≤ W.price xf * xf - W.C xf at this
    rwa [price_free h] at this
  have hH : ¬ W.High pf xf → W.D.Best true (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) := fun a =>
    (Debtor.best_or _ (Or.inl (by unfold Debtor.Feasible Debtor.war Debtor.now; simp only [ite_true]; linarith))).resolve_right a
  have hL : ¬W.Low → (game W xf).MirrorLow := by
    intro hn
    unfold Game.MirrorLow
    rw [e2]
    refine ⟨?_,Or.inl hn⟩
    change W.D.Best false (W.D.y0 + (W.D.φ0 - W.D.κ))
    exact (Debtor.best_or _ (Or.inr (by unfold Debtor.Feasible Debtor.war Debtor.now
                                        simp only [Bool.false_eq_true, ite_false]; linarith))).resolve_left hn
  exact ⟨⟨fun c => f0 (by simpa using c.tail), f0⟩,
    fun a => f1 (hH a), fun a => f2 (hL a), fun a b => f3 (hH a) (hL b)⟩

theorem tune_rising (h : (W.game xf).Rising) (a e : ℝ) : ((W.edgeTune a e).game xf).Rising :=
  ⟨h.ρ_mono,h.slope⟩

theorem tune_falling (h : (W.game xf).Falling) (a e : ℝ) : ((W.edgeTune a e).game xf).Falling :=
  ⟨h.ρ_mono,h.slope⟩

/-- Both rules have a solution at every weight and the asserted number
    of changes, not merely a lower bound witnessed at selected points. -/
structure JointExact (W : World) (pf xf zf : ℝ) (n : ℕ) (r : Bool)
    : Prop extends W.Joint pf xf zf n r where
  old_exact : Exactly W.Only n
  priority_exact : Exactly W.OnlyT n

theorem Joint.exact_of {n : ℕ} {r : Bool} (h : W.Joint pf xf zf n r)
    (ho : ¬ Changes W.Only n (!r)) (ht : ¬ Changes W.OnlyT n (!r)) :
    W.JointExact pf xf zf n r :=
  ⟨h, exact_of_oriented h.old ho, exact_of_oriented h.priority ht⟩

end World

theorem Lin.natural_joint {l : Lin} (hl : l.Ok)
    (h : l.world.Natural (l.A-l.cap) l.cap 1)
    {n : ℕ} {r : Bool} (hw : Changes l.world.Only n r) :
    ∃ a e : ℝ, (l.world.edgeTune a e).Natural (l.A-l.cap) l.cap 1 ∧
      (l.world.edgeTune a e).Joint (l.A-l.cap) l.cap 1 n r := by
  have hr : (l.world.game l.cap).EdgeRise := by
    apply Game.edgeRise_of_slope (World.game_regular h.regular) h.sooner
      (fun hb => h.free ((World.free_iff h.regular true).mp hb)) (K := l.A) (hl.cap0.trans hl.capA)
    intro x hx y hy hxy
    rw [lin_revenue hl hx,lin_revenue hl hy,lin_surplus hl hx,lin_surplus hl hy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]
  obtain ⟨a,e,_,hj⟩ := World.joint_example h.regular rfl h.sooner h.strict.claims_pos hr hw
  exact ⟨a,e,⟨hj.regular,hj.strict,h.sooner,h.free,h.concave⟩,hj⟩

theorem Bent.mirror_joint {l : Bent} (hl : l.Ok) (hm : l.world.Mirror 3 1 1)
    {n : ℕ} {r : Bool} (hw : Changes l.world.Only n r) :
    ∃ a e : ℝ, (l.world.edgeTune a e).Mirror 3 1 1 ∧ (l.world.edgeTune a e).Joint 3 1 1 n r := by
  have hr : (l.world.game 1).EdgeRise := by
    apply Game.edgeRise_of_slope (World.game_regular hm.regular) hm.sooner
      (fun hb => hm.free ((World.free_iff hm.regular true).mp hb)) (K := 8) (by norm_num)
    intro x hx y hy hxy
    obtain ⟨s,hs,rfl⟩ := Bent.root hx
    obtain ⟨t,ht,rfl⟩ := Bent.root hy
    rw [Bent.revenue hl hs,Bent.revenue hl ht,Bent.surplus hl hs,Bent.surplus hl ht]
    have hst : s ≤ t := by nlinarith [hs.1,ht.1]
    have h1 := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 2-(s+t) by linarith [hs.2,ht.2])
    have h2 := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ s^2+s*t+t^2 by
      nlinarith [sq_nonneg s,sq_nonneg t,mul_nonneg hs.1 ht.1])
    linarith
  obtain ⟨a,e,_,hj⟩ := World.joint_example hm.regular rfl hm.sooner hm.strict.claims_pos hr hw
  exact ⟨a,e,⟨hj.regular,hj.strict,hm.sooner,hm.free,World.tune_falling hm.falling a e⟩,hj⟩

theorem Bent.flat_joint {l : Bent} (hl : l.Ok) (hh : l.rh < 3)
    {r : Bool} (hw : Changes l.flat.Only 2 r) :
    ∃ W : World, W.JointExact 1 3 1 2 r ∧ W.D.κ < W.D.φ0 ∧ ¬W.Free 1 3 true ∧
      (W.game 3).Rising ∧ (W.game 3).Falling := by
  have reg := Bent.flat_regular hl
  have hk : l.flat.D.κ < l.flat.D.φ0 := by
    show l.φ0 + -l.Δ < l.φ0; linarith [hl.Δ0]
  have hf := Bent.flat_not_free hl hh
  have hp : 0 < l.flat.claims := by
    show 0 < l.α * (l.φ0 + -l.Δ + 1 / 2 * (3 / 2))
    exact mul_pos hl.α0 (by linarith [hl.owed])
  have hr : (l.flat.game 3).EdgeRise := by
    apply Game.edgeRise_of_slope (World.game_regular reg) hk
      (fun hb => hf ((World.free_iff reg true).mp hb)) (K := 1) zero_lt_one
    intro x hx y hy _
    rw [Bent.flat_revenue hl hx,Bent.flat_revenue hl hy,Bent.flat_surplus hl hx,Bent.flat_surplus hl hy]
    linarith
  obtain ⟨a,e,_,hj⟩ := World.joint_example reg rfl hk hp hr hw
  obtain ⟨hu,hd⟩ := Bent.flat_constant hl
  have hu' := World.tune_rising hu a e
  have hd' := World.tune_falling hd a e
  have cup := (World.one_direction hj.regular hk hf).2.2 hu' hd'
  have cpt := (World.one_directionT hj.regular hk hf).2.2 hu' hd'
  exact ⟨_,⟨hj,⟨⟨r,hj.old⟩,cup⟩,⟨⟨r,hj.priority⟩,cpt⟩⟩,hk,hf,hu',hd'⟩

theorem flat_both_exact (r : Bool) :
    ∃ W : World, W.JointExact 1 3 1 2 r ∧ W.D.κ < W.D.φ0 ∧ ¬W.Free 1 3 true ∧
      (W.game 3).Rising ∧ (W.game 3).Falling := by
  cases r
  · obtain ⟨a,b,c⟩ := Bent.flat_DRD
    exact Bent.flat_joint Bent.f1_ok (by norm_num [Bent.f1])
      (changes_two le_rfl (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 3) a b c)
  · obtain ⟨a,b,c⟩ := Bent.flat_RDR
    exact Bent.flat_joint Bent.f2_ok (by norm_num [Bent.f2])
      (changes_two le_rfl (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2) a b c)
end QR01
