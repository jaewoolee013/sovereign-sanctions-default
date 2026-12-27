import QR01Compare
/- Test BSP's tie rule in the three-change example, not the two-change "back". -/
open Set Filter Topology QR01 QR01.Lin
namespace Review
theorem backThreeGap {η : ℝ} (hη : 1 < η) (q p x z : ℝ) (r : Bool) :
    ¬ back3.world.OptT η q p x z r := by
  rintro ⟨⟨hp,hd⟩,win⟩
  obtain ⟨⟨a,b⟩,ha,hw⟩ := play_iff back3_ok hp
  change x ≤ 6 at b
  have gap : back3.world.welfare η p x z r < linPay back3 η 3 false := by
    rw [hw η]
    cases r
    · have ne : x ≠ 3 := by
        rintro rfl
        apply hd rfl
        have e1 := World.price_unique pattern_RDRD.1 (x := 3) (by constructor <;> norm_num)
          hp.market.price hp.market.buys hp.market.clear
        have e2 := World.price_unique pattern_RDRD.1 (x := 3) (p := 9) (z := 1)
          (by constructor <;> norm_num) (by norm_num)
          ((buys_iff back3_ok (by norm_num) (by norm_num [back3]) 1).2 rfl)
          (by show (1:ℝ)+(12-9-1)=3; norm_num)
        rw [e1, ← e2]
        have he : (9:ℝ)*3-back3.world.C 3 = 27 := by show (9:ℝ)*3-0=27; norm_num
        rw [he]
        exact (best_iff back3_ok (v := 27) (by norm_num) true).2
          (by norm_num [back3])
      norm_num [back3] at ha
      have c : 3 < x := lt_of_le_of_ne (by nlinarith) (Ne.symm ne)
      have dv : 0 < x*(12-x)-27 := by nlinarith
      norm_num [linPay,back3]
      nlinarith [mul_pos (sub_pos.mpr hη) dv]
    · norm_num [linPay,back3]
      have dv : 0 ≤ x*(12-x) := by nlinarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ η - 1) dv]
  have hc : ContinuousAt (fun y => linPay back3 η y false) 3 := by
    unfold linPay
    fun_prop
  have ev := (hc.eventually (lt_mem_nhds gap)).filter_mono (nhdsWithin_le_nhds (s := Ioi 3))
  have iv : ∀ᶠ y in nhdsWithin (3:ℝ) (Ioi 3), y ∈ Ioo 3 6 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨y,hy,lo,hi⟩ := (ev.and iv).exists
  have dy : 27 < y*(12-y) := by nlinarith
  obtain ⟨s,t,u,h⟩ := reach back3_ok (x := y) (r := false)
    ⟨by linarith,by show y ≤ 6;linarith⟩ (by norm_num [back3]; linarith)
  have no : back3.world.PlayT s t y u false := by
    refine ⟨h, fun _ k => ?_⟩
    have c := (play_iff back3_ok (r := true) ⟨h.limit,h.market,k⟩).2.1
    norm_num [back3] at c
    linarith
  have hv := win s t y u false no
  rw [(play_iff back3_ok h).2.2 η] at hv
  exact (not_lt_of_ge hv) hy
#print axioms backThreeGap
end Review
