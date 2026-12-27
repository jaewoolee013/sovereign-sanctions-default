import QR02SwitchZero
import QR02Exist

open Set
noncomputable section
namespace QR01

theorem Game.priority_front_word {g : Game} (h : g.Regular) (hs : ContinuousOn g.S (Icc 0 g.x0))
    (hg : Continuous g.G) (hk : g.D.φ0 ≤ g.D.κ)
    (η : ℝ) (he : 0 ≤ η) (r : Bool) (ho : g.Only η r) : g.OnlyT η r := by
  have hn : ¬g.OutT η (!r) := fun ⟨x,hx⟩ => ho.2 ⟨x,priority_to_opt_front h hk he hx⟩
  obtain ⟨s,x,hx⟩ := existsT_front h hs hg hk he
  refine ⟨?_,hn⟩
  by_cases hsr : s = r
  · subst s; exact ⟨x,hx⟩
  · have : s = !r := by cases s <;> cases r <;> simp_all
    subst s
    exact (hn ⟨x,hx⟩).elim

namespace Lin

/-- With no debt receipt the front branch can still change twice. -/
theorem no_claims_front :
    (front 0).world.Regular 1 3 1 ∧ (front 0).world.claims = 0 ∧
    ¬(front 0).world.Free 1 3 true ∧
    (∀ η : ℝ, 0 ≤ η → ∃ s q p x z, (front 0).world.OptT η q p x z s) ∧
    Exactly (front 0).world.OnlyT 2 := by
  have ok := front_ok (α := 0) le_rfl
  have h : (front 0).world.Regular 1 3 1 := by
    have := world_regular ok; norm_num [front] at this; exact this
  have hk : (front 0).world.D.φ0 < (front 0).world.D.κ := by norm_num [front,world,debtor]
  have hf : ¬(front 0).world.Free 1 3 true := by
    have h' := mt (free_iff_lin ok true).mp (by norm_num [front])
    norm_num [front] at h'; exact h'
  have hh : Front (front 0) (5/2) := by refine ⟨ok,?_,?_,?_,?_⟩ <;> norm_num [front]
  have hs := World.surplus_cont h
  have hg := World.game_regular h
  have hc : Continuous ((front 0).world.game 3).G := continuous_id
  have tr : ∀ η, 0 ≤ η → ∀ r, (front 0).world.Only η r → (front 0).world.OnlyT η r := by
    simp only [World.only_iff h,World.onlyT_iff h]
    exact Game.priority_front_word hg hs hc hk.le
  refine ⟨h,by norm_num [World.claims,front,world],hf,
    fun η he => (World.existsT_iff h η).mpr (Game.existsT_front hg hs hc hk.le he),
    exact_of_oriented (r := false) ?_ ((World.priority_bounds h).2.1 hk hf).1⟩
  apply changes_two (a := 0) (b := 1) (c := 2) le_rfl zero_lt_one (by norm_num)
  · exact tr 0 le_rfl _ ((hh.default_iff le_rfl).mpr (by norm_num [gain,front]))
  · exact tr 1 zero_le_one _ ((hh.repay_iff zero_le_one).mpr (by norm_num [gain,front]))
  · exact tr 2 (by norm_num) _ ((hh.default_iff (by norm_num)).mpr (by norm_num [gain,front]))

def noDebt : Lin := ⟨12,6,2,-1,1,27,15,1/2,0⟩
lemma noDebt_ok : noDebt.Ok := by constructor <;> norm_num [noDebt]
lemma noDebt_back : Back noDebt 3 := by
  refine ⟨noDebt_ok,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [noDebt]

/-- At zero claims the order D to R is attained with strict damage and
    global existence when d is positive. -/
theorem no_claims_back :
    ∃ W : World, W.Regular 6 6 1 ∧ W.claims = 0 ∧ W.D.κ < W.D.φ0 ∧
      ¬W.Free 6 6 true ∧ W.D.φ0 - W.D.κ < 6*6-W.C 6 ∧
      StrictMono W.G ∧ Continuous W.G ∧
      (∀ η : ℝ, 0 ≤ η → ∃ s q p x z, W.OptT η q p x z s) ∧ Exactly W.OnlyT 1 := by
  have reg : noDebt.world.Regular 6 6 1 := by
    have := world_regular noDebt_ok; norm_num [noDebt] at this; exact this
  have hk : noDebt.world.D.κ < noDebt.world.D.φ0 := by norm_num [world,debtor,noDebt]
  have hf : ¬noDebt.world.Free 6 6 true := by
    have h' := mt (free_iff_lin noDebt_ok true).mp (by norm_num [noDebt])
    norm_num [noDebt] at h'
    exact h'
  have hw : Changes noDebt.world.Only 1 false := by
    apply changes_one (a := 0) (b := 1) le_rfl zero_lt_one
    · exact (noDebt_back.default_iff le_rfl).mpr (by norm_num [Back.best,Back.other,noDebt])
    · exact (noDebt_back.repay_iff zero_le_one).mpr (by norm_num [Back.best,Back.other,noDebt])
  have hg := World.game_regular reg
  have hs := World.surplus_cont reg
  have hr : (noDebt.world.game 6).EdgeRise := by
    apply Game.edgeRise_of_slope hg hk (fun h' => hf ((World.free_iff reg true).mp h')) (K := 12) (by norm_num)
    intro x hx y hy hxy
    change (noDebt.world.game noDebt.cap).ρ y - (noDebt.world.game noDebt.cap).ρ x ≤
      12 * ((noDebt.world.game noDebt.cap).S y - (noDebt.world.game noDebt.cap).S x)
    rw [lin_revenue noDebt_ok hx,lin_revenue noDebt_ok hy,lin_surplus noDebt_ok hx,lin_surplus noDebt_ok hy]
    change (12-y)*y - (12-x)*x ≤ 12*(1+y-(1+x))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]
  obtain ⟨a,ha⟩ := Game.exists_threshold hg hk
  obtain ⟨u,hu,hw'⟩ := Game.tune_word hg hs rfl hk ((World.changes_iff reg _ _).mp hw) a
  let W := noDebt.world.edgeTune a (u/2)
  have h := World.edgeTune_regular reg a (half_pos hu)
  have hL : W.claims = 0 := by norm_num [W,World.edgeTune,World.claims,world,noDebt]
  have hboth := Game.tune_agree hg hk hr ha (half_pos hu) hs
  refine ⟨W,h,hL,hk,hf,?_,QR02.Switch.smooth_strict (half_pos hu) a,QR02.Switch.smooth_cont _ _,
    fun η he => (World.existsT_iff h η).mpr (hboth η he).1,
    exact_of_oriented (r := false) ?_ (World.zero_claims h hk hf hL).1.1⟩
  · norm_num [W,World.edgeTune,world,debtor,noDebt]
  · exact (World.changesT_iff h 1 false).mpr (Game.priority_word
      (hw' _ (half_pos hu) (half_lt_self hu)) (fun η he => (hboth η he).2))

end Lin
end QR01
