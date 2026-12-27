import QR02Physical
import QR02Exist
import QR02SwitchSlope
noncomputable section
open Set QR01
namespace QR02.Oil

variable {w : Oil} {D : Debtor} {L : ℝ}

/-- A root of the debtor problem. This can be the embargo itself. -/
structure Cut (w : Oil) (D : Debtor) (b : ℝ) : Prop where
  debtor : D.Regular
  cost : D.κ < D.φ0
  free : ¬ D.Best true (D.y0 + w.revenue w.xf)
  hb : b ∈ Icc 0 w.xf
  repay : D.Best true (D.y0+w.revenue b)
  default : D.Best false (D.y0+w.revenue b)
  last : ∀ y ∈ Icc 0 w.xf, D.Best true (D.y0+w.revenue y) → y ≤ b

theorem make_cut (hd : D.Regular) (hk : D.κ < D.φ0)
    (hf : ¬ D.Best true (D.y0 + w.revenue w.xf))
    (he : ∃ x ∈ Icc 0 w.xf, D.Best true (D.y0 + w.revenue x)) : ∃ b, Cut w D b := by
  have h := w.game_regular hd (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  obtain ⟨x,hx,hr⟩ := he
  obtain ⟨b,m,c⟩ := Game.et_last_R h hf ⟨x,hx,hr⟩
  exact ⟨b, hd,hk,hf,c.1.1,c.1.2,(Game.dt_close_adm h hk c.2).2,fun y hy a => m.2 ⟨hy,a⟩⟩

/-- Strict endpoint principle for both fiscal branches, valid for arbitrary claims. -/
theorem endpoint_strict {η a x c : ℝ} (hη : 0 ≤ η) (h : a < x) (k : x < c) (r : Bool) :
    let p := fun y => (w.game D id L).pay η y r
    p x < max (p a) (p c) := by
  let p := fun y => (w.game D id L).pay η y r
  have eq : (c-x)*(p a-p x) + (x-a)*(p c-p x) =
      (x-a)*(c-x)*(c-a)*(w.θ/2+11*η/8) := by
    unfold p Game.pay Game.harm Debtor.war Game.res game
    simp only [revenue,price,cost,surplus,id_eq]
    ring
  have hθ := w.hθ
  have hp : 0 < (x-a)*(c-x)*(c-a)*(w.θ/2+11*η/8) := by
    have := sub_pos.mpr h
    have := sub_pos.mpr k
    have := sub_pos.mpr (h.trans k)
    positivity
  rw [←eq] at hp
  change p x < max (p a) (p c)
  by_contra hn
  obtain ⟨ha,hc⟩ := max_le_iff.mp (not_lt.mp hn)
  exact not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k.le) (sub_nonpos.mpr ha))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr hc))) hp

lemma endpoint_le {η a x c : ℝ} (hη : 0 ≤ η) (h : a ≤ x) (k : x ≤ c) (r : Bool) :
    let p := fun y => (w.game D id L).pay η y r
    p x ≤ max (p a) (p c) := by
  rcases h.eq_or_lt with rfl|hh
  · exact le_max_left _ _
  rcases k.eq_or_lt with rfl|kk
  · exact le_max_right _ _
  exact (endpoint_strict hη hh kk r).le

namespace Cut
variable {b : ℝ} (c : w.Cut D b)
include c

lemma below : b < w.xf := lt_of_le_of_ne c.hb.2 fun e => c.free (e ▸ c.repay)
lemma fiscal_lt : w.revenue b < w.revenue w.xf := by
  have h := w.game_regular c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have e := Game.rd_strict_res h c.cost (x:=b) (y:=w.xf) ⟨c.hb,c.repay⟩ ⟨Game.mem_x0 h,c.free⟩
  exact lt_of_add_lt_add_left e

lemma r0 (L : ℝ) : (w.game D id L).Adm 0 true := by
  have h := w.game_regular c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have d := (Game.sets_are_intervals h (w.game_shape _ _ _) (r:=false) c.cost c.free).2
  exact d 0 b ⟨c.hb,c.repay⟩ le_rfl c.hb.1

lemma rf (L : ℝ) : (w.game D id L).Adm b true := ⟨c.hb,c.repay⟩
lemma db (L : ℝ) : (w.game D id L).Adm b false := ⟨c.hb,c.default⟩
lemma dfT (L : ℝ) : (w.game D id L).AdmT w.xf false := ⟨⟨w.xf_pos.le,le_rfl⟩, c.free⟩

lemma df (L : ℝ) : (w.game D id L).Adm w.xf false := by
  have h := w.game_regular c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  exact Game.admT_adm h (c.dfT _)

lemma lower {x : ℝ} (hx : (w.game D id L).AdmT x false) : b < x := by
  have h := w.game_regular c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have d := (Game.sets_are_intervals h (w.game_shape _ _ _) (r:=false) c.cost c.free).2
  exact lt_of_not_ge fun he => (Game.admD_eq.mp hx).2 (d x b (c.rf _) hx.1.1 he).2

lemma priority_D_free (hL : 0 ≤ L) {η x : ℝ} (he : 0 ≤ η)
    (ho : (w.game D id L).OptT η x false) : x = w.xf := by
  have h := w.game_regular c.debtor monotone_id hL
  have o := Game.optT_to_opt_free_D h w.surplus_cont.continuousOn continuous_id c.free he ho
  exact le_antisymm ho.1.1.2 (le_of_not_gt fun hx =>
    not_le_of_gt (endpoint_strict he (c.lower ho.1) hx false)
      (max_le (o.2 _ _ (c.db L)) (o.2 _ _ (c.df L))))

lemma upper_R {η x : ℝ} (he : 0 ≤ η) (hx : (w.game D id L).Adm x true) :
    let p := fun y => (w.game D id L).pay η y true
    p x ≤ max (p 0) (p b) := endpoint_le he hx.1.1 (c.last _ hx.1 hx.2) true

lemma upper_D {η x : ℝ} (he : 0 ≤ η) (hx : (w.game D id L).Adm x false) :
    let p := fun y => (w.game D id L).pay η y false
    p x ≤ max (p b) (p w.xf) := by
  rcases le_total b x with h|h
  · exact endpoint_le he h hx.1.2 false
  apply le_trans _ (le_max_left _ _)
  have hn := w.game_regular c.debtor (show Monotone (id : ℝ → ℝ) from monotone_id) (le_refl 0)
  have hrev : D.y0+w.revenue b ≤ D.y0+w.revenue x := Game.rd_res hn c.cost (c.rf _) hx
  have hs : w.surplus x ≤ w.surplus b := w.surplus_strictMono.monotoneOn hx.1 c.hb h
  change w.surplus x + 0 - η*(D.y0+w.revenue x-D.φ0) ≤ w.surplus b + 0 - η*(D.y0+w.revenue b-D.φ0)
  linarith [mul_le_mul_of_nonneg_left hrev he]

/-- No D-only, R-only, D-only observations, even across missing weights. -/
theorem no_DRD (hL : 0 ≤ L) : ¬ Changes (w.game D id L).OnlyT 2 false := by
  rintro ⟨η,inc,h0,h⟩
  have a : (w.game D id L).OnlyT (η 0) false := by simpa using h 0 (by decide)
  have k : (w.game D id L).OnlyT (η 1) true := by simpa using h 1 (by decide)
  have e : (w.game D id L).OnlyT (η 2) false := by simpa using h 2 (by decide)
  have hl := inc 0 1 (by decide) (by decide)
  have hu := inc 1 2 (by decide) (by decide)
  obtain ⟨x,hx⟩ := a.1
  obtain ⟨z,hz⟩ := e.1
  rw [c.priority_D_free hL h0 hx] at hx
  rw [c.priority_D_free hL (h0.trans (hl.trans hu).le) hz] at hz
  have hreg := w.game_regular c.debtor monotone_id hL
  have cv := fun {t : ℝ} (ht : 0 ≤ t) => Game.optT_to_opt_free_D hreg
      w.surplus_cont.continuousOn continuous_id c.free (x:=w.xf) (r:=false) ht
  have mid := Game.opt_between (cv h0 hx) (cv (h0.trans (hl.trans hu).le) hz) hl.le hu.le
  exact k.2 ⟨_,c.dfT L,fun _ _ ha => mid.2 _ _ (Game.admT_adm hreg ha)⟩
end Cut
end QR02.Oil
