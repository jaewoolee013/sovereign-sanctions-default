import QR02ExistExamples

/-! Continuous strictly increasing damage can include the lower endpoint.
    The missing point is approached only from the default side. -/
open Set QR01 QR01.Lin
namespace QR02.Examples

noncomputable def quadG (w : ℝ) : ℝ := w * |w|

theorem quad_cont : Continuous quadG := continuous_id.mul continuous_id.abs

theorem quad_strict : StrictMono quadG := by
  intro x y hxy
  unfold quadG
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx,abs_of_pos (hx.trans_lt hxy)]
    nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < y+x)]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hxy)]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < -(x+y))]

lemma quad_nonneg {w : ℝ} (hw : 0 ≤ w) : quadG w = w^2 := by
  rw [quadG,abs_of_nonneg hw,sq]

noncomputable def marginal (A b x : ℝ) : ℝ := (A-x-b)*(2+x*(A-x)+b*(A-b))

/-- Every secant is strictly above the limiting marginal increment. -/
lemma marginal_iff {A b c η : ℝ} (hbc : b < c) (ha : 2*c ≤ A)
    (hs : 2 + 2*b*(A-b) < (A-c-b)^2) (he : 0 ≤ η) :
    (∀ x ∈ Ioc b c, x-b < η*((1+x*(A-x))^2 - (1+b*(A-b))^2)) ↔
      1 ≤ η*marginal A b b := by
  have hfac : ∀ x, (1+x*(A-x))^2 - (1+b*(A-b))^2 = (x-b)*marginal A b x := by
    intro x; unfold marginal; ring
  constructor
  · intro h
    have hc : Continuous (fun x => -(η*marginal A b x)) := by unfold marginal; fun_prop
    have hu : ∀ x ∈ Ioc b c, -(η*marginal A b x) ≤ -1 := by
      intro x hx
      have hp := h x hx
      rw [hfac, ← mul_assoc, mul_comm η, mul_assoc] at hp
      have ht : 1 < η*marginal A b x :=
        lt_of_mul_lt_mul_left (by simpa only [mul_one] using hp) (sub_pos.mpr hx.1).le
      linarith
    have hh := Existence.onClosure hc.continuousOn hu b
      (by rw [closure_Ioc hbc.ne]; exact ⟨le_rfl,hbc.le⟩)
    exact neg_le_neg_iff.mp hh
  · intro h x hx
    have hpos : 0 < η := lt_of_le_of_ne he fun e => by rw [← e,zero_mul] at h; linarith
    have hdiff : 2 + 2*b*(A-b) < (A-x-b)^2 :=
      hs.trans_le (by nlinarith [hx.2, mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.2] : 0 ≤ (A-x-b)+(A-c-b))])
    have hgt : marginal A b b < marginal A b x := by
      unfold marginal
      nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hdiff)]
    have ht := h.trans_lt (mul_lt_mul_of_pos_left hgt hpos)
    rw [hfac]
    nlinarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr hx.1)]

/-- The family l uses default resources 1 before oil and a cost
    difference of 3. At b the debtor is indifferent. -/
lemma quad_iff {l : Lin} (hl : l.Ok) (he1 : l.e = 1) (hd : l.Δ = -3) {L : ℝ} (hL : l.α*(l.φ0+l.Δ+1/2*l.B) = L)
    {b : ℝ} (hb : 0 ≤ b) (hbc : b < l.cap) (ha : 2*l.cap ≤ l.A)
    (hr : l.rh = b*(l.A-b)) (hs : 2 + 2*b*(l.A-b) < (l.A-l.cap-b)^2) (η : ℝ) :
    η ∈ (alter l quadG).MissingT ↔ 0 ≤ η ∧ 1 ≤ η*marginal l.A b b ∧
      ∀ x ∈ Icc 0 b, x+L-b < η*((4+x*(l.A-x))^2 - (1+b*(l.A-b))^2) := by
  have hm := quad_strict.monotone
  have reg := alter_regular hl hm
  have hgr := World.game_regular reg
  have hS := World.surplus_cont reg
  have reimb : ∀ x ∈ Icc 0 l.cap, (side l quadG).D.Best true ((side l quadG).res x) ↔ x ≤ b := by
    intro x hx
    rw [side_best hl hm hx]
    simp only [ite_true, hd, hr]
    have ht : 0 < l.A-x-b := by linarith [hx.2]
    constructor
    · intro h
      by_contra hn
      nlinarith [mul_pos (sub_pos.mpr (not_le.mp hn)) ht]
    · intro h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) ht.le]
  have hbor : (side l quadG).BorderT b := Or.inl
    ⟨fun hx => hbc.not_ge ((reimb _ ⟨hl.cap0.le,le_rfl⟩).mp hx),
      ⟨⟨hb,hbc.le⟩,(reimb b ⟨hb,hbc.le⟩).mpr le_rfl⟩,fun x hx => (reimb x hx.1).mp hx.2⟩
  have hcost : (side l quadG).D.κ < (side l quadG).D.φ0 := by
    show l.φ0+l.Δ < l.φ0; linarith
  have hpay : ∀ x ∈ Icc 0 l.cap, ∀ r, (side l quadG).pay η x r =
      1+x+(if r then L else 0)-η*((if r then 4 else 1)+x*(l.A-x))^2 := by
    intro x hx r
    rw [side_pay hl hm hx, hL,he1,hd]
    have hv := mul_nonneg hx.1 (sub_nonneg.mpr (hx.2.trans hl.capA.le))
    cases r <;> simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] <;>
      rw [quad_nonneg (by linarith)] <;> ring
  have hpb : (side l quadG).pay η b false = 1+b-η*(1+b*(l.A-b))^2 := by
    simpa using hpay b ⟨hb,hbc.le⟩ false
  rw [World.missingT_reduce reg]
  change 0 ≤ η ∧ ¬(side l quadG).ExistsT η ↔ _
  constructor
  · rintro ⟨he,hn⟩
    obtain ⟨_,z,hz,hg⟩ := (Game.no_optT_iff hgr hS quad_cont he).mp hn
    have eq := ((Game.borderT_last hgr b).mp hbor).unique ((Game.borderT_last hgr z).mp hz)
    subst z
    have hh := ((side l quadG).gapT_pay η b).mp hg
    refine ⟨he,(marginal_iff hbc ha hs he).mp ?_,?_⟩
    · intro x hx
      have hxc : x ∈ Icc 0 l.cap := ⟨hb.trans hx.1.le,hx.2⟩
      have hh' := hh x false ⟨hxc,fun ht => hx.1.not_ge ((reimb x hxc).mp ht)⟩
      simp only [hpay x hxc,hpb,Bool.false_eq_true,ite_false] at hh'
      linarith
    · intro x hx
      have hxc : x ∈ Icc 0 l.cap := ⟨hx.1,hx.2.trans hbc.le⟩
      have hh' := hh x true ⟨hxc,(reimb x hxc).mpr hx.2⟩
      simp only [hpay x hxc,hpb,ite_true] at hh'
      linarith
  · rintro ⟨he,h1,h2⟩
    refine ⟨he,(Game.no_optT_iff hgr hS quad_cont he).mpr
      ⟨hcost,b,hbor,((side l quadG).gapT_pay η b).mpr ?_⟩⟩
    intro x r hx
    rw [hpay x hx.1,hpb]
    cases r
    · have hx' : b < x := lt_of_not_ge fun ht => Game.dt_miss hx ((reimb x hx.1).mpr ht)
      simp only [Bool.false_eq_true,ite_false]
      linarith [(marginal_iff hbc ha hs he).mpr h1 x ⟨hx',hx.1.2⟩]
    · simp only [ite_true]
      linarith [h2 x ⟨hx.1.1,(reimb x hx.1).mp hx.2⟩]

noncomputable def boundFamily (a : ℝ) : Lin := ⟨8,2,4,-3,1,7,2,1/2,a⟩
noncomputable def rayFamily (a : ℝ) : Lin := ⟨4,1,4,-3,1,0,2,1/2,a⟩

/-- A closed left endpoint at zero or positive recovery. -/
theorem boundFamily_exact {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) :
    (alter (boundFamily a) quadG).Regular 6 2 1 ∧
    (alter (boundFamily a) quadG).claims = 2*a ∧
    (alter (boundFamily a) quadG).MissingT = Ico (1/96) ((1-2*a)/48) := by
  have hl : (boundFamily a).Ok := by constructor <;> norm_num [boundFamily]; exact ha.1
  refine ⟨?_,?_,?_⟩
  · have hr := alter_regular hl quad_strict.monotone
    norm_num [boundFamily] at hr ⊢
    exact hr
  · norm_num [World.claims,alter,Lin.world,Lin.debtor,boundFamily]
    ring
  ext η
  rw [quad_iff hl rfl rfl (L := 2*a) (by norm_num [boundFamily]; ring) (b := 1)
    (by norm_num) (by norm_num [boundFamily]) (by norm_num [boundFamily])
    (by norm_num [boundFamily]) (by norm_num [boundFamily])]
  norm_num [boundFamily,marginal]
  constructor
  · rintro ⟨_,h1,h2⟩
    have ht := h2 0 le_rfl zero_le_one
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    refine ⟨by linarith,by linarith,?_⟩
    intro x hx hxl
    have hh : 56*x+16 ≤ (4+x*(8-x))^2 := by
      nlinarith [sq_nonneg (x*(8-x)),mul_nonneg hx (sub_nonneg.mpr hxl)]
    have ht : 0 ≤ η := by linarith
    rcases lt_or_ge (56*x) 48 with hc | hc
    · nlinarith [mul_le_mul_of_nonneg_left hh ht,
        mul_pos (sub_pos.mpr h2) (sub_pos.mpr hc),
        mul_nonneg (sub_nonneg.mpr ha.2) hx]
    · have hh' : 64*x+16 ≤ (4+x*(8-x))^2 := by
        nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ (8-x)^2-8)]
      have strict : 0 < (4+x*(8-x))^2 - 64 := by linarith
      have base : 96*(x+2*a-1) < (4+x*(8-x))^2 - 64 := by linarith [ha.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) strict.le]

theorem rayFamily_exact {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/16)) :
    (alter (rayFamily a) quadG).Regular 3 1 1 ∧
    (alter (rayFamily a) quadG).claims = 2*a ∧
    (alter (rayFamily a) quadG).MissingT = Ici (1/8) := by
  have hl : (rayFamily a).Ok := by constructor <;> norm_num [rayFamily]; exact ha.1
  refine ⟨?_,?_,?_⟩
  · have hr := alter_regular hl quad_strict.monotone
    norm_num [rayFamily] at hr ⊢
    exact hr
  · norm_num [World.claims,alter,Lin.world,Lin.debtor,rayFamily]
    ring
  ext η
  rw [quad_iff hl rfl rfl (L := 2*a) (by norm_num [rayFamily]; ring) (b := 0)
    (by norm_num) (by norm_num [rayFamily]) (by norm_num [rayFamily])
    (by norm_num [rayFamily]) (by norm_num [rayFamily])]
  norm_num [rayFamily,marginal]
  constructor
  · rintro ⟨_,h1,_⟩
    linarith
  · intro h
    exact ⟨by linarith,by linarith,by linarith [ha.2]⟩

noncomputable abbrev closedBounded := boundFamily 0
noncomputable abbrev closedRay := rayFamily 0

theorem closedBounded_exact :
    (alter closedBounded quadG).Regular 6 2 1 ∧ (alter closedBounded quadG).claims = 0 ∧
      (alter closedBounded quadG).MissingT = Ico (1/96) (1/48) := by
  simpa [closedBounded] using boundFamily_exact (a:=0) (by norm_num)

theorem closedRay_exact :
    (alter closedRay quadG).Regular 3 1 1 ∧ (alter closedRay quadG).claims = 0 ∧
      (alter closedRay quadG).MissingT = Ici (1/8) := by
  simpa [closedRay] using rayFamily_exact (a:=0) (by norm_num)

end QR02.Examples
