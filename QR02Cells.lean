import QR02Formula
import QR02OilPriority
import QR02SwitchTransfer

/-! The shorter sharp patterns in the physical market. The market, the two
discount factors and the face value stay fixed. The fiscal threshold and
current cost difference are debtor primitives. Only the linear payoffs are
used for bounding, while actual choices use strictly increasing damage. -/
noncomputable section
open Set QR01 QR02.Switch
namespace QR02.Oil.Cells
open Ex

def loan (b δ L : ℝ) : Lin :=
  ⟨53/2,4,δ+1,-δ,1,w.revenue b,30,1/2,L/16⟩

abbrev debt (b δ L : ℝ) := (loan b δ L).debtor

def damage (b : ℝ) := smooth (1+w.revenue b) (1/100)
abbrev lin (b δ L : ℝ) := w.game (debt b δ L) id L
abbrev actual (b δ L : ℝ) := w.game (debt b δ L) (damage b) L

structure Valid (b δ L : ℝ) : Prop where
  hb : 1 ≤ b
  htop : b < 4
  hd : 0 < δ
  hmax : δ ≤ 43
  hl : 0 < L
  hu : L < 16

variable {b δ L : ℝ}

theorem strict (b : ℝ) : StrictMono (damage b) :=
  smooth_strict (by norm_num) _

theorem cont (b : ℝ) : Continuous (damage b) := smooth_cont _ _

namespace Valid
variable (v : Valid b δ L)
include v

lemma mem : b ∈ Icc 0 w.xf := by
  rw [xf_eq]; exact ⟨by linarith [v.hb],v.htop.le⟩

lemma params : (loan b δ L).Ok := by
  have ha := w.revenue_nonneg v.mem
  have hp := v.hd
  have hl := v.hl
  constructor <;> norm_num [loan] <;> linarith

lemma ownership : (loan b δ L).α ∈ Ioo (0:ℝ) 1 ∧
    (loan b δ L).α*((debt b δ L).κ + 1/2*(debt b δ L).B) = L := by
  norm_num [loan,debt,Lin.debtor]
  constructor <;> linarith [v.hl,v.hu]

lemma bestR {x : ℝ} (hx : x ∈ Icc 0 w.xf) :
    (debt b δ L).Best true ((debt b δ L).y0+w.revenue x) ↔ x ≤ b := by
  rw [Lin.best_iff v.params (w.revenue_nonneg hx),← revenue_mono.le_iff_le hx v.mem]
  change (0 ≤ -δ * (w.revenue x - w.revenue b)) ↔ _
  rw [neg_mul,←mul_neg,neg_sub,mul_nonneg_iff_of_pos_left v.hd,sub_nonneg]

lemma cut : w.Cut (debt b δ L) b := by
  refine ⟨Lin.debtor_regular v.params,?_,?_,v.mem,(v.bestR v.mem).mpr le_rfl,?_,
    fun _ hx h => (v.bestR hx).mp h⟩
  · norm_num [debt,Lin.debtor,loan]
    linarith [v.hd]
  · rw [v.bestR ⟨w.xf_pos.le,le_rfl⟩,xf_eq]
    exact not_le.mpr v.htop
  · rw [Lin.best_iff v.params (w.revenue_nonneg v.mem)]
    norm_num [loan]

lemma high : (debt b δ L).Best false ((debt b δ L).y0 + w.revenue w.xf -
    ((debt b δ L).φ0-(debt b δ L).κ)) ↔ w.revenue b ≤ 43-δ := by
  have f : w.revenue w.xf = 43 := by norm_num [xf_eq,revenue_eq]
  have e : (debt b δ L).φ0-(debt b δ L).κ = δ := by
    simp only [debt,Lin.debtor,loan]; ring
  rw [f,e,add_sub_assoc,Lin.best_iff v.params (sub_nonneg.mpr v.hmax)]
  change (-δ*(43-δ-w.revenue b) ≤ 0) ↔ _
  rw [neg_mul,neg_nonpos,mul_nonneg_iff_of_pos_left v.hd,sub_nonneg]

lemma low : (debt b δ L).Best true ((debt b δ L).y0 +
    ((debt b δ L).φ0-(debt b δ L).κ)) ↔ δ ≤ w.revenue b := by
  have e : (debt b δ L).φ0-(debt b δ L).κ = δ := by
    simp only [debt,Lin.debtor,loan]; ring
  rw [e,Lin.best_iff v.params v.hd.le]
  change (0 ≤ -δ*(δ-w.revenue b)) ↔ _
  rw [neg_mul,←mul_neg,neg_sub,mul_nonneg_iff_of_pos_left v.hd,sub_nonneg]

lemma tie {x : ℝ} (hd : (lin b δ L).Adm x false) (hr : (lin b δ L).Adm x true) :
    x = b := by
  have hx : x ∈ Icc 0 w.xf := hd.1
  have hh : (debt b δ L).Best false ((debt b δ L).y0+w.revenue x) := hd.2
  rw [Lin.best_iff v.params (w.revenue_nonneg hx)] at hh
  change -δ * (w.revenue x - w.revenue b) ≤ 0 at hh
  rw [neg_mul,neg_nonpos,mul_nonneg_iff_of_pos_left v.hd,sub_nonneg] at hh
  exact le_antisymm ((v.bestR hx).mp hr.2) ((revenue_mono.le_iff_le v.mem hx).mp hh)

lemma edge : (lin b δ L).EdgeRise := by
  intro x hd hr
  have ex := v.tie hd hr
  subst x
  refine ⟨33,by norm_num,fun ε he => ?_⟩
  let s := min (ε/17) (w.xf-b)
  have hs : 0 < s := lt_min (by positivity) (sub_pos.mpr v.cut.below)
  have hu : s ≤ ε/17 := min_le_left _ _
  have htop : s ≤ w.xf-b := min_le_right _ _
  have hy : b+s ∈ Icc 0 w.xf := ⟨by linarith [v.hb],by linarith⟩
  refine ⟨b+s,hy,revenue_mono v.mem hy (by linarith),?_⟩
  change w.revenue (b+s) < w.revenue b + ε ∧
    w.revenue (b+s) - w.revenue b ≤ 33 * (w.surplus (b+s) - w.surplus b)
  rw [revenue_eq,revenue_eq,surplus_eq,surplus_eq]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right v.hb hs.le]

lemma all (η : ℝ) (he : 0 ≤ η) :
    (actual b δ L).ExistsT η ∧
    ∀ x r, (actual b δ L).Opt η x r ↔ (actual b δ L).OptT η x r := by
  have hh : ∀ x, (lin b δ L).Adm x false → (lin b δ L).Adm x true →
      (lin b δ L).D.war false ((lin b δ L).res x) = 1+w.revenue b := by
    intro x hd hr
    rw [v.tie hd hr]
    change (debt b δ L).y0 + w.revenue b - (debt b δ L).φ0 = 1+w.revenue b
    simp only [debt,Lin.debtor,loan]
    ring
  exact Game.tune_agree (w.game_regular v.cut.debtor monotone_id v.hl.le) v.cut.cost
    v.edge hh (show (0:ℝ) < 1/100 by norm_num) w.surplus_cont.continuousOn η he

end Valid
end QR02.Oil.Cells
