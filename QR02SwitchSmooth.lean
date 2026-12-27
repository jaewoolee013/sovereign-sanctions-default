import QR02SwitchCore
import QR02SwitchRise
import QR02World

/-!
# Finite patterns can be retained under both tie rules

D is the expensive action. Original damage is the identity. At any
common reply threshold use a small, increasing, continuous perturbation
with zero right slope. The damage loss is quadratically small compared
with the surplus gain. Every finite weight then has an optimizer, and
the two tie rules yield exactly the same optimizers.
-/
noncomputable section
open Set
namespace QR02.Switch

def smooth (a e t : ℝ) : ℝ := a + e * bump 0 ((t - a) / e)

theorem smooth_cont (a e : ℝ) : Continuous (smooth a e) :=
  continuous_const.add (continuous_const.mul ((bump_continuous 0).comp
    ((continuous_id.sub continuous_const).div_const e)))

theorem smooth_strict {e : ℝ} (he : 0 < e) (a : ℝ) : StrictMono (smooth a e) := by
  intro s t h
  exact add_lt_add_right (mul_lt_mul_of_pos_left (bump_strictMono 0
    ((div_lt_div_iff_of_pos_right he).mpr (sub_lt_sub_right h a))) he) _

theorem smooth_close {e : ℝ} (he : 0 < e) (a t : ℝ) :
    t ≤ smooth a e t ∧ smooth a e t ≤ t + e := by
  let u := (t-a) / e
  let c := max 0 (min 1 (0 + 1 - u))
  have h₀ : 0 ≤ c := le_max_left _ _
  have h₁ : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ht : e*u = t-a := mul_div_cancel₀ _ he.ne'
  have hu : bump 0 u ≤ u + 1 := by
    change u + c^2/2 ≤ u+1
    nlinarith
  unfold smooth
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (bump_ge 0 u) he.le],
         by linarith [mul_le_mul_of_nonneg_left hu he.le]⟩

theorem smooth_delta {e s t : ℝ} (he : 0 < e) (hst : s ≤ t) (ht : t ≤ s+e) :
    smooth s e t - smooth s e s = (t-s)^2 / (2*e) := by
  have h₀ : 0 ≤ (t-s) / e := div_nonneg (sub_nonneg.mpr hst) he.le
  have h₁ : (t-s) / e ≤ 0 + 1 := (div_le_iff₀ he).mpr (by linarith)
  unfold smooth
  rw [bump_mid h₀ h₁, sub_self, zero_div, bump_mid le_rfl (by norm_num)]
  field_simp
  ring

/-- Quantitative improvement for any nonnegative finite weight. -/
theorem smooth_gain {e η K z s t : ℝ} (he : 0 < e) (hη : 0 ≤ η) (hK : 0 < K)
    (hst : s < t) (ht : t < s + e / ((η+1)*K+1)) (hz : t-s ≤ K*z) :
    η * (smooth s e t - smooth s e s) < z := by
  have hd : 0 < (η+1)*K+1 := by positivity
  have h₁ := (lt_div_iff₀ hd).mp (show t-s < e / ((η+1)*K+1) by linarith)
  have h₂ : t-s < e := by nlinarith only [h₁, mul_pos (sub_pos.mpr hst) (mul_pos (show 0 < η+1 by linarith) hK)]
  have h₃ : η*K*(t-s) < 2*e := by nlinarith only [h₁, hst, he, mul_pos (sub_pos.mpr hst) hK]
  rw [smooth_delta he hst.le (by linarith), ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hK.le
  nlinarith only [mul_lt_mul_of_pos_right h₃ (sub_pos.mpr hst),
    mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*e)]

end QR02.Switch

namespace QR01.Game
open QR02.Switch
variable {g : Game}

/-- The single net war budget at all debtor ties, or an arbitrary
    value when there are no ties. -/
theorem exists_threshold (h : g.Regular) (hk : g.D.κ < g.D.φ0) :
    ∃ a, ∀ x, g.Adm x false → g.Adm x true → g.D.war false (g.res x) = a := by
  by_cases ht : ∃ x, g.Adm x false ∧ g.Adm x true
  · obtain ⟨x,hD,hR⟩ := ht
    have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hk
    refine ⟨g.D.war false (g.res x),fun y hd hr' => ?_⟩
    rcases lt_trichotomy (g.res x) (g.res y) with hlt|he|hlt
    · exact ((Debtor.best_strict h.debtor hr hD.2 hlt).2 hr'.2).elim
    · rw [he]
    · exact ((Debtor.best_strict h.debtor hr hd.2 hlt).2 hR.2).elim
  · exact ⟨0,fun x hd hr => (ht ⟨x,hd,hr⟩).elim⟩

def edgeTune (g : Game) (a e : ℝ) : Game := {g with G := smooth a e}

theorem edgeTune_regular (h : g.Regular) {e : ℝ} (he : 0 < e) (a : ℝ) :
    (g.edgeTune a e).Regular :=
  ⟨h.debtor,h.x0_nonneg,h.ρ_cont,h.ρ_nonneg,h.S_mono,
   (smooth_strict he a).monotone,h.L_nonneg⟩

theorem tune_opt_strict (h : g.Regular) (hk : g.D.κ < g.D.φ0) (hr : g.EdgeRise) {a e : ℝ}
    (ha : ∀ x, g.Adm x false → g.Adm x true → g.D.war false (g.res x) = a)
    (he : 0 < e) {η x : ℝ} (hη : 0 ≤ η) (ho : (g.edgeTune a e).Opt η x false) :
    ¬g.D.Best true (g.res x) := by
  intro hb
  have hx : g.Adm x true := ⟨ho.1.1,hb⟩
  obtain ⟨K,hK,hs⟩ := hr x ho.1 hx
  obtain ⟨y,hy,hxy,hy',hz⟩ := hs (e / ((η+1)*K+1)) (by positivity)
  have h1 : g.D.war false (g.res x) < g.D.war false (g.res y) := by
    unfold Debtor.war res; linarith
  have h2 : g.D.war false (g.res y) < g.D.war false (g.res x) + e / ((η+1)*K+1) := by
    unfold Debtor.war res; linarith
  have h3 : g.D.war false (g.res y) - g.D.war false (g.res x) ≤ K * (g.S y - g.S x) := by
    unfold Debtor.war res; linarith
  have gain := smooth_gain he hη hK h1 h2 h3
  rw [ha x ho.1 hx] at gain
  have hp : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hk
  have hD : g.Adm x false := ho.1
  have hyD : g.Adm y false := ⟨hy,Debtor.best_up h.debtor hp hD.2 (by unfold res; linarith)⟩
  have h' := ho.2 y false hyD
  · change g.S y + g.claim false - η * smooth a e (g.D.war false (g.res y)) ≤
        g.S x + g.claim false - η * smooth a e (g.D.war false (g.res x)) at h'
    rw [ha x ho.1 hx] at h'
    linarith


/-- A perturbation leaves every admitted label unchanged. Every old
    strict optimum has positive slack against the opposite compact set. -/
theorem label_margin (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hk : g.D.κ < g.D.φ0) {η : ℝ} {r : Bool}
    (ho : g.Only η r) : ∃ x, g.Adm x r ∧ ∃ d : ℝ, 0 < d ∧
      ∀ y, g.Adm y (!r) → g.pay η y (!r) + d ≤ g.pay η x r := by
  obtain ⟨x,hx⟩ := ho.1
  refine ⟨x,hx.1,?_⟩
  have hc : IsCompact {y | g.Adm y (!r)} := by
    cases r
    · exact repay_compact h
    · exact adm_compact h (r := false) (by simpa [Debtor.now] using hk)
  by_cases hn : {y | g.Adm y (!r)}.Nonempty
  · obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hn
      ((pay_cont h hS hG η (!r)).mono (fun _ hy => hy.1))
    refine ⟨g.pay η x r - g.pay η y (!r),sub_pos.mpr (strictly_better ho hx hy),?_⟩
    intro z hz
    have hle : g.pay η z (!r) ≤ g.pay η y (!r) := hmax hz
    linarith
  · exact ⟨1,zero_lt_one,fun y hy => (hn ⟨y,hy⟩).elim⟩

theorem tune_pay (hid : g.G = id) {e η : ℝ} (he : 0 < e) (hη : 0 ≤ η)
    (a x : ℝ) (r : Bool) :
    g.pay η x r - η*e ≤ (g.edgeTune a e).pay η x r ∧
      (g.edgeTune a e).pay η x r ≤ g.pay η x r := by
  obtain ⟨h1,h2⟩ := smooth_close he a (g.D.war r (g.res x))
  unfold pay harm
  rw [hid]
  simp only [id_eq,edgeTune,res,claim]
  unfold res at h1 h2
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2 hη]
  · linarith [mul_le_mul_of_nonneg_left h1 hη]

theorem tune_preserves (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hid : g.G = id) (hk : g.D.κ < g.D.φ0) {η : ℝ} {r : Bool}
    (hη : 0 ≤ η) (ho : g.Only η r) : ∃ u : ℝ, 0 < u ∧
    ∀ a e : ℝ, 0 < e → e < u → (g.edgeTune a e).Only η r := by
  obtain ⟨x,hx,d,hd,hgap⟩ := label_margin h hS (by rw [hid]; exact continuous_id) hk ho
  refine ⟨d / (η+1), by positivity, fun a e he he' => ?_⟩
  have hn : ¬ (g.edgeTune a e).Out η (!r) := by
    rintro ⟨y,hy⟩
    have h1 := hy.2 x r hx
    have h2 := (tune_pay hid he hη a x r).1
    have h3 := (tune_pay hid he hη a y (!r)).2
    have h4 := hgap y hy.1
    have h5 := (lt_div_iff₀ (by positivity : 0 < η + 1)).mp he'
    linarith
  refine ⟨?_,hn⟩
  have ex := exists_opt (edgeTune_regular h he a) hS (smooth_cont a e) hη
  cases r
  · exact ex.resolve_left hn
  · exact ex.resolve_right hn

end QR01.Game
