import QR02Comprehensive
/-! Generalization of QR02Endpoints and QR02Formula to any retained shares.
The curvature argument also covers convex receipts and the zero-share limit. -/
noncomputable section
open Set QR01
namespace QR02.Oil
variable {w : Oil} {s : Shares} {D : Debtor} {L : ℝ}

/-- A root of the debtor problem. This can be the embargo itself. -/
structure SCut (w : Oil) (s : Shares) (D : Debtor) (b : ℝ) : Prop where
  debtor : D.Regular
  cost : D.κ < D.φ0
  free : ¬ D.Best true (D.y0 + w.cash s w.xf)
  hb : b ∈ Icc 0 w.xf
  repay : D.Best true (D.y0+w.cash s b)
  default : D.Best false (D.y0+w.cash s b)
  last : ∀ y ∈ Icc 0 w.xf, D.Best true (D.y0+w.cash s y) → y ≤ b

theorem make_scut (hd : D.Regular) (hk : D.κ < D.φ0)
    (hf : ¬ D.Best true (D.y0 + w.cash s w.xf))
    (he : ∃ x ∈ Icc 0 w.xf, D.Best true (D.y0 + w.cash s x)) : ∃ b, SCut w s D b := by
  have h := w.shared_regular s D _ _ hd (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  obtain ⟨x,hx,hr⟩ := he
  obtain ⟨b,m,c⟩ := Game.et_last_R h hf ⟨x,hx,hr⟩
  exact ⟨b, hd,hk,hf,c.1.1,c.1.2,(Game.dt_close_adm h hk c.2).2,fun y hy a => m.2 ⟨hy,a⟩⟩

/-- Positive curvature gives endpoint dominance. With nonpositive
curvature the payoff is strictly decreasing on the nonnegative axis. -/
theorem share_endpoint_strict {η a x c : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    (h : a < x) (k : x < c) (r : Bool) :
    let p := fun y => (w.shared s D id L).pay η y r
    p x < max (p a) (p c) := by
  let p := fun y => (w.shared s D id L).pay η y r
  change p x < max (p a) (p c)
  by_cases hq : 0 < w.θ/2-η*s.h
  · have eq : (c-x)*(p a-p x) + (x-a)*(p c-p x) =
        (x-a)*(c-x)*(c-a)*(w.θ/2-η*s.h) := by
      unfold p Game.pay Game.harm Debtor.war Game.res shared
      simp only [cash,poly,surplus,id_eq]
      ring
    have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr k))
      (sub_pos.mpr (h.trans k))) hq
    rw [←eq] at hp
    by_contra hn
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (not_lt.mp hn)
    exact not_lt_of_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k.le) (sub_nonpos.mpr h₁))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr h₂))) hp
  · have hp : 0 < η := lt_of_le_of_ne hη (fun e => by
      rw [← e] at hq
      linarith [w.hθ])
    have hk : 0 < w.k s := by
      by_contra! hn
      obtain ⟨ht,hu⟩ := (w.k_zero_iff s).mp (le_antisymm hn (w.k_nonneg s))
      unfold Shares.h at hq
      rw [ht,hu] at hq
      linarith [w.hθ]
    have eq : p x-p a = (x-a)*((w.θ/2-η*s.h)*(x+a)-η*w.k s) := by
      unfold p Game.pay Game.harm Debtor.war Game.res shared
      simp only [cash,poly,surplus,id_eq]
      ring
    apply lt_of_lt_of_le _ (le_max_left _ _)
    apply sub_neg.mp
    rw [eq]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr
      (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hq)
        (by linarith)) (mul_pos hp hk)))

lemma share_endpoint_le {η a x c : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (h : a ≤ x) (k : x ≤ c) (r : Bool) :
    let p := fun y => (w.shared s D id L).pay η y r
    p x ≤ max (p a) (p c) := by
  rcases h.eq_or_lt with rfl|hh
  · exact le_max_left _ _
  rcases k.eq_or_lt with rfl|kk
  · exact le_max_right _ _
  exact (share_endpoint_strict hη ha hh kk r).le

namespace SCut
variable {b : ℝ} (c : w.SCut s D b)
include c

lemma below : b < w.xf := lt_of_le_of_ne c.hb.2 fun e => c.free (e ▸ c.repay)
lemma fiscal_lt : w.cash s b < w.cash s w.xf := by
  have h := w.shared_regular s D _ _ c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have e := Game.rd_strict_res h c.cost (x:=b) (y:=w.xf) ⟨c.hb,c.repay⟩ ⟨Game.mem_x0 h,c.free⟩
  exact lt_of_add_lt_add_left e

lemma down (L : ℝ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) w.xf) (hb : x ≤ b) :
    (w.shared s D id L).Adm x true := by
  have h := w.shared_regular s D id 0 c.debtor monotone_id le_rfl
  rcases w.shared_cover s D id 0 with e|e
  · exact (Game.sets_are_intervals h e (r:=false) c.cost c.free).2 x b ⟨c.hb,c.repay⟩ hx.1 hb
  · exact ⟨hx,Game.best_down h c.cost c.repay
      (add_le_add_right (e.ρ_mono.monotoneOn hx c.hb hb) _) (Game.feasible_default h hx)⟩

lemma r0 (L : ℝ) : (w.shared s D id L).Adm 0 true :=
  c.down L 0 ⟨le_rfl,w.xf_pos.le⟩ c.hb.1

lemma rf (L : ℝ) : (w.shared s D id L).Adm b true := ⟨c.hb,c.repay⟩
lemma db (L : ℝ) : (w.shared s D id L).Adm b false := ⟨c.hb,c.default⟩
lemma dfT (L : ℝ) : (w.shared s D id L).AdmT w.xf false := ⟨⟨w.xf_pos.le,le_rfl⟩, c.free⟩

lemma df (L : ℝ) : (w.shared s D id L).Adm w.xf false := by
  have h := w.shared_regular s D _ _ c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  exact Game.admT_adm h (c.dfT _)

lemma lower {x : ℝ} (hx : (w.shared s D id L).AdmT x false) : b < x := by
  exact lt_of_not_ge fun he => (Game.admD_eq.mp hx).2 (c.down L x hx.1 he).2

lemma priority_D_free (hL : 0 ≤ L) {η x : ℝ} (he : 0 ≤ η)
    (ho : (w.shared s D id L).OptT η x false) : x = w.xf := by
  have h := w.shared_regular s D _ _ c.debtor monotone_id hL
  have o := Game.optT_to_opt_free_D h w.surplus_cont.continuousOn continuous_id c.free he ho
  exact le_antisymm ho.1.1.2 (le_of_not_gt fun hx =>
    not_le_of_gt (share_endpoint_strict he c.hb.1 (c.lower ho.1) hx false)
      (max_le (o.2 _ _ (c.db L)) (o.2 _ _ (c.df L))))

lemma upper_R {η x : ℝ} (he : 0 ≤ η) (hx : (w.shared s D id L).Adm x true) :
    let p := fun y => (w.shared s D id L).pay η y true
    p x ≤ max (p 0) (p b) := share_endpoint_le he le_rfl hx.1.1 (c.last _ hx.1 hx.2) true

lemma upper_D {η x : ℝ} (he : 0 ≤ η) (hx : (w.shared s D id L).Adm x false) :
    let p := fun y => (w.shared s D id L).pay η y false
    p x ≤ max (p b) (p w.xf) := by
  rcases le_total b x with h|h
  · exact share_endpoint_le he c.hb.1 h hx.1.2 false
  apply le_trans _ (le_max_left _ _)
  have hn := w.shared_regular s D _ _ c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have hrev : D.y0+w.cash s b ≤ D.y0+w.cash s x := Game.rd_res hn c.cost (c.rf _) hx
  have hs : w.surplus x ≤ w.surplus b := w.surplus_strictMono.monotoneOn hx.1 c.hb h
  change w.surplus x + 0 - η*(D.y0+w.cash s x-D.φ0) ≤ w.surplus b + 0 - η*(D.y0+w.cash s b-D.φ0)
  linarith [mul_le_mul_of_nonneg_left hrev he]

/-- No D-only, R-only, D-only observations, even across missing weights. -/
theorem no_DRD (hL : 0 ≤ L) : ¬ Changes (w.shared s D id L).OnlyT 2 false := by
  rintro ⟨η,inc,h0,h⟩
  have a : (w.shared s D id L).OnlyT (η 0) false := by simpa using h 0 (by decide)
  have k : (w.shared s D id L).OnlyT (η 1) true := by simpa using h 1 (by decide)
  have e : (w.shared s D id L).OnlyT (η 2) false := by simpa using h 2 (by decide)
  have hl := inc 0 1 (by decide) (by decide)
  have hu := inc 1 2 (by decide) (by decide)
  obtain ⟨x,hx⟩ := a.1
  obtain ⟨z,hz⟩ := e.1
  rw [c.priority_D_free hL h0 hx] at hx
  rw [c.priority_D_free hL (h0.trans (hl.trans hu).le) hz] at hz
  have hreg := w.shared_regular s D _ _ c.debtor monotone_id hL
  have cv := fun {t : ℝ} (ht : 0 ≤ t) => Game.optT_to_opt_free_D hreg
      w.surplus_cont.continuousOn continuous_id c.free (x:=w.xf) (r:=false) ht
  have mid := Game.opt_between (cv h0 hx) (cv (h0.trans (hl.trans hu).le) hz) hl.le hu.le
  exact k.2 ⟨_,c.dfT L,fun _ _ ha => mid.2 _ _ (Game.admT_adm hreg ha)⟩
end SCut
def SRval (w : Oil) (s : Shares) (D : Debtor) (L b η : ℝ) : ℝ :=
  max ((w.shared s D id L).pay η 0 true) ((w.shared s D id L).pay η b true)
def SDval (w : Oil) (s : Shares) (D : Debtor) (L b η : ℝ) : ℝ :=
  max ((w.shared s D id L).pay η b false) ((w.shared s D id L).pay η w.xf false)

namespace SCut
variable {w : Oil} {s : Shares} {D : Debtor} {L b η : ℝ} (c : w.SCut s D b)
include c

lemma value_R (he : 0 ≤ η) :
    (w.shared s D id L).Out η true ↔ w.SDval s D L b η ≤ w.SRval s D L b η := by
  constructor
  · rintro ⟨x,ha,hx⟩
    exact le_trans (max_le (hx _ _ (c.db L)) (hx _ _ (c.df L))) (c.upper_R he ha)
  · intro h
    obtain ⟨x,hx,eq⟩ : ∃ x, (w.shared s D id L).Adm x true ∧
        w.SRval s D L b η = (w.shared s D id L).pay η x true := by
      rcases max_choice ((w.shared s D id L).pay η 0 true) ((w.shared s D id L).pay η b true) with e|e
      · exact ⟨_, c.r0 L, e⟩
      · exact ⟨_, c.rf L, e⟩
    refine ⟨x,hx,fun y r hy => ?_⟩
    rw [←eq]; cases r
    · exact le_trans (c.upper_D he hy) h
    · exact c.upper_R he hy

lemma value_D (he : 0 ≤ η) :
    (w.shared s D id L).Out η false ↔ w.SRval s D L b η ≤ w.SDval s D L b η := by
  constructor
  · rintro ⟨x,ha,hx⟩
    exact le_trans (max_le (hx _ _ (c.r0 L)) (hx _ _ (c.rf L))) (c.upper_D he ha)
  · intro h
    obtain ⟨x,hx,eq⟩ : ∃ x, (w.shared s D id L).Adm x false ∧
        w.SDval s D L b η = (w.shared s D id L).pay η x false := by
      rcases max_choice ((w.shared s D id L).pay η b false) ((w.shared s D id L).pay η w.xf false) with e|e
      · exact ⟨_, c.db L, e⟩
      · exact ⟨_, c.df L, e⟩
    refine ⟨x,hx,fun y r hy => ?_⟩
    rw [←eq]; cases r
    · exact c.upper_D he hy
    · exact le_trans (c.upper_R he hy) h

lemma value_RT (hL : 0 ≤ L) (he : 0 ≤ η) :
    (w.shared s D id L).OutT η true ↔ w.SDval s D L b η ≤ w.SRval s D L b η := by
  have reg := w.shared_regular s D _ _ c.debtor monotone_id hL
  rw [← c.value_R he]
  exact exists_congr fun _ => ⟨Game.optT_to_opt_free_D reg w.surplus_cont.continuousOn
    continuous_id c.free he,Game.optR_to_priority reg⟩

lemma value_DT (hL : 0 ≤ L) (he : 0 ≤ η) :
    (w.shared s D id L).OutT η false ↔
      max (w.SRval s D L b η) ((w.shared s D id L).pay η b false) ≤ (w.shared s D id L).pay η w.xf false := by
  have reg := w.shared_regular s D _ _ c.debtor monotone_id hL
  constructor
  · rintro ⟨x,hx⟩
    rw [c.priority_D_free hL he hx] at hx
    have ho := Game.optT_to_opt_free_D reg w.surplus_cont.continuousOn continuous_id c.free he hx
    exact max_le (max_le (ho.2 _ _ (c.r0 _)) (ho.2 _ _ (c.rf _))) (ho.2 _ _ (c.db _))
  · intro h
    obtain ⟨hr,hd⟩ := max_le_iff.mp h
    refine ⟨w.xf,c.dfT L,fun x r hx => ?_⟩
    have ha := Game.admT_adm reg hx
    cases r
    · exact le_trans (c.upper_D he ha) (max_le hd le_rfl)
    · exact le_trans (c.upper_R he ha) hr

theorem formulas (hL : 0 ≤ L) (he : 0 ≤ η) :
    (w.shareOut s D id L false η true ↔ w.SDval s D L b η ≤ w.SRval s D L b η) ∧
    (w.shareOut s D id L false η false ↔ w.SRval s D L b η ≤ w.SDval s D L b η) ∧
    (w.shareOut s D id L true η true ↔ w.SDval s D L b η ≤ w.SRval s D L b η) ∧
    (w.shareOut s D id L true η false ↔
      max (w.SRval s D L b η) ((w.shared s D id L).pay η b false) ≤ (w.shared s D id L).pay η w.xf false) := by
  simp only [share_out_iff, Bool.false_eq_true,ite_false,ite_true]
  exact ⟨c.value_R he,c.value_D he,c.value_RT hL he,c.value_DT hL he⟩

theorem missing_formula (hL : 0 ≤ L) (he : 0 ≤ η) :
    (¬ ∃ r, w.shareOut s D id L true η r) ↔
    max (w.SRval s D L b η) ((w.shared s D id L).pay η w.xf false) < (w.shared s D id L).pay η b false := by
  rw [Bool.exists_bool, share_out_iff, share_out_iff, ite_eq_left rfl, ite_eq_left rfl, c.value_RT hL he, c.value_DT hL he]
  unfold SDval
  simp only [max_lt_iff,max_le_iff,not_or,not_and,not_le]
  grind

theorem two_linear (hL : 0 ≤ L) :
    ¬ Changes (w.shareOnly s D id L true) 2 false ∧ ∀ r, ¬ Changes (w.shareOnly s D id L true) 3 r := by
  rw [share_only_eq, ite_eq_left rfl]
  refine ⟨c.no_DRD hL,fun r h => ?_⟩
  cases r
  · exact c.no_DRD hL (h.mono (by decide))
  · exact c.no_DRD hL h.tail
end SCut
theorem all_shares_linear_two (w : Oil) (s : Shares) (D : Debtor) (L : ℝ) (hd : D.Regular) (hl : 0 ≤ L) (r : Bool) :
    ¬ Changes (w.shareOnly s D id L true) 3 r := by
  have reg := w.shared_regular s D id L hd monotone_id hl
  by_cases h : (w.shared s D id L).hardCase
  · by_cases he : ∃ x, (w.shared s D id L).Adm x true
    · obtain ⟨x,hx⟩ := he
      obtain ⟨b,c⟩ := make_scut (w:=w) (s:=s) hd h.1 h.2 ⟨x,hx.1,hx.2⟩
      exact (c.two_linear hl).2 r
    · rw [share_only_eq,ite_eq_left rfl]
      rintro ⟨η,_,_,e⟩
      have h0 := (e 0 (by decide)).1
      have h1 := (e 1 (by decide)).1
      rw [ite_eq_left (by decide)] at h0
      rw [ite_eq_right (by decide)] at h1
      cases r
      · obtain ⟨x,hx⟩ := h1
        exact he ⟨x,hx.1⟩
      · obtain ⟨x,hx⟩ := h0
        exact he ⟨x,hx.1⟩
  · rw [share_only_eq,ite_eq_left rfl]; exact Game.outside_bound reg w.surplus_strictMono h true r

end QR02.Oil
