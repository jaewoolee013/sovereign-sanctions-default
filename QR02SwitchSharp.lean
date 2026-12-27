import QR02SwitchExamples
/-!
# Simultaneous exact attainment for the directional classes

The witness weights for the unperturbed economies are from Q-R01
Natural, Bent, and Flat. All conclusions below concern a single,
strictly increasing and continuous modified damage function per case.
Each example admits a maximizer at every nonnegative weight and both
rules have exactly the stated number of changes in that same economy.
-/
open Set
namespace QR01

/-- Four sharp cases for concave total demand and also for rising slopes. -/
theorem natural_both_exact :
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ ¬W.High pf xf ∧ ¬W.Low ∧ (W.game xf).Rising ∧ W.JointExact pf xf zf 3 true) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ W.High pf xf ∧ ¬W.Low ∧ (W.game xf).Rising ∧ W.JointExact pf xf zf 2 false) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ ¬W.High pf xf ∧ W.Low ∧ (W.game xf).Rising ∧ W.JointExact pf xf zf 2 true) ∧
    (∃ W pf xf zf, World.Natural W pf xf zf ∧ W.High pf xf ∧ W.Low ∧ (W.game xf).Rising ∧ W.JointExact pf xf zf 1 false) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨-, a, b, c, d⟩ := Lin.pattern_RDRD
    have hb : Lin.Back Lin.back3 3 := by refine ⟨Lin.back3_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Lin.back3]
    have nm := Lin.natural hb (by norm_num [Lin.back3]) (by norm_num [Lin.back3])
    have hw : Changes Lin.back3.world.Only 3 true :=
      changes_three (a := 0) (b := 1 / 10) (c := 1 / 2) (d := 2) le_rfl (by norm_num) (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num) (by norm_num)) (d 2 (by norm_num))
    obtain ⟨a₀,e₀,hm,hj⟩ := Lin.natural_joint hb.ok nm hw
    have hH : ¬World.High Lin.back3.world (Lin.back3.A - Lin.back3.cap) Lin.back3.cap := by
      rw [Lin.high_iff hb.ok (by norm_num [Lin.back3])]; norm_num [Lin.back3]
    have hL : ¬World.Low Lin.back3.world := by
      rw [Lin.low_iff hb.ok (by norm_num [Lin.back3])]; norm_num [Lin.back3]

    have hR := World.tune_rising (lin_rising hb.ok (by norm_num [Lin.back3])) a₀ e₀
    refine ⟨_,_,_,_,hm,hH,hL,hR,hj.exact_of ?_ ?_⟩
    · exact (World.three_changes_primitive hm.regular hm.sooner hm.free hm.concave).2
    · exact (World.three_changes_primitiveT hm.regular hm.sooner hm.free hm.concave).2
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_DRD_back
    have hb : Lin.Back Lin.back2 1 := by refine ⟨Lin.back2_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Lin.back2]
    have nm := Lin.natural hb (by norm_num [Lin.back2]) (by norm_num [Lin.back2])
    have hw : Changes Lin.back2.world.Only 2 false :=
      changes_two (a := 0) (b := 1 / 2) (c := 1) le_rfl (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num))
    obtain ⟨a₀,e₀,hm,hj⟩ := Lin.natural_joint hb.ok nm hw
    have hH : World.High Lin.back2.world (Lin.back2.A - Lin.back2.cap) Lin.back2.cap := by
      rw [Lin.high_iff hb.ok (by norm_num [Lin.back2])]; norm_num [Lin.back2]
    have hL : ¬World.Low Lin.back2.world := by
      rw [Lin.low_iff hb.ok (by norm_num [Lin.back2])]; norm_num [Lin.back2]

    have hR := World.tune_rising (lin_rising hb.ok (by norm_num [Lin.back2])) a₀ e₀
    refine ⟨_,_,_,_,hm,hH,hL,hR,hj.exact_of ?_ ?_⟩
    · exact (World.finer_primitive hm.regular hm.sooner hm.free hm.concave).1 hH
    · exact (World.finer_primitiveT hm.regular hm.sooner hm.free hm.concave).1 hH
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_RDR_free
    have hb := Lin.back4_back
    have nm := Lin.natural hb (by norm_num [Lin.back4]) (by norm_num [Lin.back4])
    have hw : Changes Lin.back4.world.Only 2 true :=
      changes_two (a := 0) (b := 1 / 10) (c := 1) le_rfl (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num))
    obtain ⟨a₀,e₀,hm,hj⟩ := Lin.natural_joint hb.ok nm hw
    have hH : ¬World.High Lin.back4.world (Lin.back4.A - Lin.back4.cap) Lin.back4.cap := by
      rw [Lin.high_iff hb.ok (by norm_num [Lin.back4])]; norm_num [Lin.back4]
    have hL : World.Low Lin.back4.world := by
      rw [Lin.low_iff hb.ok (by norm_num [Lin.back4])]; norm_num [Lin.back4]

    have hR := World.tune_rising (lin_rising hb.ok (by norm_num [Lin.back4])) a₀ e₀
    refine ⟨_,_,_,_,hm,hH,hL,hR,hj.exact_of ?_ ?_⟩
    · exact (World.finer_primitive hm.regular hm.sooner hm.free hm.concave).2.1 hL
    · exact (World.finer_primitiveT hm.regular hm.sooner hm.free hm.concave).2.1 hL
  · obtain ⟨-, a, b⟩ := Lin.pattern_DR_back
    have hb := Lin.back5_back
    have nm := Lin.natural hb (by norm_num [Lin.back5]) (by norm_num [Lin.back5])
    have hw : Changes Lin.back5.world.Only 1 false :=
      changes_one (a := 0) (b := 1) le_rfl (by norm_num) (a 0 le_rfl (by norm_num)) (b _ (by norm_num))
    obtain ⟨a₀,e₀,hm,hj⟩ := Lin.natural_joint hb.ok nm hw
    have hH : World.High Lin.back5.world (Lin.back5.A - Lin.back5.cap) Lin.back5.cap := by
      rw [Lin.high_iff hb.ok (by norm_num [Lin.back5])]; norm_num [Lin.back5]
    have hL : World.Low Lin.back5.world := by
      rw [Lin.low_iff hb.ok (by norm_num [Lin.back5])]; norm_num [Lin.back5]

    have hR := World.tune_rising (lin_rising hb.ok (by norm_num [Lin.back5])) a₀ e₀
    refine ⟨_,_,_,_,hm,hH,hL,hR,hj.exact_of ?_ ?_⟩
    · exact ((World.finer_primitive hm.regular hm.sooner hm.free hm.concave).2.2 hH hL).1
    · exact ((World.finer_primitiveT hm.regular hm.sooner hm.free hm.concave).2.2 hH hL).1

/-- Four sharp cases for falling slopes. -/
theorem mirror_both_exact :
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ W.High pf xf ∧ W.Low ∧ W.JointExact pf xf zf 3 false) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ W.High pf xf ∧ ¬W.Low ∧ W.JointExact pf xf zf 2 false) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ ¬W.High pf xf ∧ W.Low ∧ W.JointExact pf xf zf 2 true) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ ¬W.High pf xf ∧ ¬W.Low ∧ W.JointExact pf xf zf 1 true) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a, b, c, d⟩ := Bent.pattern_DRDR
    have mm := Bent.mirror Bent.b1_ok (by norm_num [Bent.b1])
    have hw : Changes Bent.b1.world.Only 3 false :=
      changes_three le_rfl (by norm_num : (0:ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 8) a b c d
    obtain ⟨a₀,e₀,hm,hj⟩ := Bent.mirror_joint Bent.b1_ok mm hw
    have hH : World.High Bent.b1.world 3 1 := by
      rw [Bent.high_iff Bent.b1_ok (by norm_num [Bent.b1])]; norm_num [Bent.b1]
    have hL : World.Low Bent.b1.world := by
      rw [Bent.low_iff Bent.b1_ok]; norm_num [Bent.b1]
    have old := mirror_market.1 _ _ _ _ hm
    have cur := World.mirror_upperT hm.regular hm.sooner hm.free hm.falling
    exact ⟨_,_,_,_,hm,hH,hL,hj.exact_of (old.1.2) (cur.1.2)⟩
  · obtain ⟨a, b, c⟩ := Bent.pattern_DRD
    have mm := Bent.mirror Bent.b2_ok (by norm_num [Bent.b2])
    have hw : Changes Bent.b2.world.Only 2 false :=
      changes_two le_rfl (by norm_num : (0:ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 2) a b c
    obtain ⟨a₀,e₀,hm,hj⟩ := Bent.mirror_joint Bent.b2_ok mm hw
    have hH : World.High Bent.b2.world 3 1 := by
      rw [Bent.high_iff Bent.b2_ok (by norm_num [Bent.b2])]; norm_num [Bent.b2]
    have hL : ¬World.Low Bent.b2.world := by
      rw [Bent.low_iff Bent.b2_ok]; norm_num [Bent.b2]
    have old := mirror_market.1 _ _ _ _ hm
    have cur := World.mirror_upperT hm.regular hm.sooner hm.free hm.falling
    exact ⟨_,_,_,_,hm,hH,hL,hj.exact_of (old.2.2.1 hL) (cur.2.2.1 hL)⟩
  · obtain ⟨a, b, c⟩ := Bent.pattern_RDR
    have mm := Bent.mirror Bent.b3_ok (by norm_num [Bent.b3])
    have hw : Changes Bent.b3.world.Only 2 true :=
      changes_two le_rfl (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 4) a b c
    obtain ⟨a₀,e₀,hm,hj⟩ := Bent.mirror_joint Bent.b3_ok mm hw
    have hH : ¬World.High Bent.b3.world 3 1 := by
      rw [Bent.high_iff Bent.b3_ok (by norm_num [Bent.b3])]; norm_num [Bent.b3]
    have hL : World.Low Bent.b3.world := by
      rw [Bent.low_iff Bent.b3_ok]; norm_num [Bent.b3]
    have old := mirror_market.1 _ _ _ _ hm
    have cur := World.mirror_upperT hm.regular hm.sooner hm.free hm.falling
    exact ⟨_,_,_,_,hm,hH,hL,hj.exact_of (old.2.1 hH) (cur.2.1 hH)⟩
  · obtain ⟨a, b⟩ := Bent.pattern_RD
    have mm := Bent.mirror Bent.b4_ok (by norm_num [Bent.b4])
    have hw : Changes Bent.b4.world.Only 1 true :=
      changes_one le_rfl (by norm_num : (0:ℝ) < 1) a b
    obtain ⟨a₀,e₀,hm,hj⟩ := Bent.mirror_joint Bent.b4_ok mm hw
    have hH : ¬World.High Bent.b4.world 3 1 := by
      rw [Bent.high_iff Bent.b4_ok (by norm_num [Bent.b4])]; norm_num [Bent.b4]
    have hL : ¬World.Low Bent.b4.world := by
      rw [Bent.low_iff Bent.b4_ok]; norm_num [Bent.b4]
    have old := mirror_market.1 _ _ _ _ hm
    have cur := World.mirror_upperT hm.regular hm.sooner hm.free hm.falling
    exact ⟨_,_,_,_,hm,hH,hL,hj.exact_of (old.2.2.2 hH hL) (cur.2.2.2 hH hL)⟩

/-- At the small-revenue boundary equality, R to D is attained with no gaps. -/
theorem small_both_exact :
    ∃ (W : World) (pf xf zf : ℝ), W.Natural pf xf zf ∧ pf * xf - W.C xf = W.D.φ0 - W.D.κ ∧
      W.JointExact pf xf zf 1 true := by
  obtain ⟨_,_,_,a,b⟩ := Lin.pattern_RD_back
  have hw : Changes Lin.back6.world.Only 1 true :=
    changes_one (a := 0) (b := 1) le_rfl (by norm_num) (a 0 le_rfl (by norm_num)) (b _ (by norm_num))
  have hm := Lin.natural Lin.back6_back (by norm_num [Lin.back6]) (by norm_num [Lin.back6])
  obtain ⟨a₀,e₀,h,hj⟩ := Lin.natural_joint Lin.back6_ok hm hw
  have hh : (Lin.back6.A - Lin.back6.cap) * Lin.back6.cap - Lin.back6.world.C Lin.back6.cap =
      Lin.back6.world.D.φ0 - Lin.back6.world.D.κ := by norm_num [Lin.back6,Lin.world,Lin.debtor]
  refine ⟨_,_,_,_,h,hh,hj.exact_of ?_ ?_⟩
  · exact (World.no_reversal_primitive h.regular h.free hh.le).1
  · exact ((World.priority_bounds h.regular).2.2.2.2.2 h.free hh.le).1
end QR01
