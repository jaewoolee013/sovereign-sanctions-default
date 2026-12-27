import QR02AllOwnership
import QR02FixedExample

/-! Exact D-only to R-only changes for a fixed pair of import and debt shares. -/
noncomputable section
open Set QR01
namespace QR02.Oil.SCut
variable {w : Oil} {s : Shares} {D : Debtor} {b L t : ℝ} (c : w.SCut s D b)

include c in
lemma surplus_ratio {x : ℝ} (hx : x ∈ Icc 0 w.xf) :
    (w.θ/2 * w.retainedRatio s x) * w.cash s x = w.surplus x := by
  rw [mul_assoc,c.ratio_id hx]
  unfold surplus
  ring

/-- Raw monetary units, without the positive rescaling by 2/θ. -/
def lines : Lines where
  a := w.surplus b
  A := w.surplus w.xf
  B := w.cash s b
  J := w.cash s w.xf
  δ := D.φ0-D.κ
  u := w.θ/2*w.retainedRatio s b
  z := (w.surplus w.xf-w.surplus b)/(w.cash s w.xf-w.cash s b)
  hu := mul_nonneg (half_pos w.hθ).le (div_nonneg c.hb.1 (c.denom_pos c.hb).le)
  huz := by
    rw [lt_div_iff₀ (sub_pos.mpr c.fiscal_lt),mul_sub,c.surplus_ratio c.hb]
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (c.ratio_lt) (half_pos w.hθ)) (c.free_pos)
    rw [c.surplus_ratio ⟨w.xf_pos.le,le_rfl⟩] at h
    linarith
  hB := w.cash_nonneg s c.hb
  hJ := c.fiscal_lt
  ea := c.surplus_ratio c.hb
  ez := div_mul_cancel₀ _ (sub_pos.mpr c.fiscal_lt).ne'

lemma left_score (w : Oil) (D : Debtor) (L t x : ℝ) :
    (w.shared s D id L).pay t x true =
      (L - t*(D.y0-D.κ)) + (w.surplus x - w.cash s x*t) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,
    shared,id_eq,ite_true]
  ring

lemma right_score (w : Oil) (D : Debtor) (L t x : ℝ) :
    (w.shared s D id L).pay t x false =
      ((D.φ0-D.κ)*t - t*(D.y0-D.κ)) + (w.surplus x - w.cash s x*t) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,
    shared,id_eq,Bool.false_eq_true,ite_false]
  ring

lemma max_shift (x y z : ℝ) : max (x+y) (x+z) = x + max y z := by
  rcases le_total y z with h|h
  · rw [max_eq_right (show x+y ≤ x+z by linarith),max_eq_right h]
  · rw [max_eq_left (show x+z ≤ x+y by linarith),max_eq_left h]

lemma difference (L t : ℝ) :
    w.SDval s D L b t - w.SRval s D L b t = c.lines.Q t - L := by
  have hs : w.surplus 0 = 0 := by simp [surplus]
  simp only [SDval,SRval,left_score,right_score,w.cash_zero s,hs,zero_mul,
    sub_zero,max_shift,Lines.Q,lines]
  ring

lemma edge_iff (L t : ℝ) :
    (w.shared s D id L).pay t b false ≤ (w.shared s D id L).pay t w.xf false ↔
      t ≤ c.lines.z := by
  rw [← c.lines.db_le t,right_score,right_score]
  change _ ↔ w.surplus b - w.cash s b*t ≤ w.surplus w.xf - w.cash s w.xf*t
  constructor <;> intro <;> linarith

lemma out_R (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.shareOut s D id L T t true ↔ c.lines.Q t ≤ L := by
  obtain ⟨a,_,b',_⟩ := c.formulas hL ht
  have e := c.difference L t
  cases T
  · rw [a]
    constructor <;> intro <;> linarith
  · rw [b']
    constructor <;> intro <;> linarith

lemma out_D (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.shareOut s D id L T t false ↔ L ≤ c.lines.Q t ∧ (T = true → t ≤ c.lines.z) := by
  obtain ⟨_,a,_,a'⟩ := c.formulas hL ht
  have e := c.difference L t
  have h : w.SRval s D L b t ≤ w.SDval s D L b t ↔ L ≤ c.lines.Q t := by
    constructor <;> intro <;> linarith
  cases T
  · simp only [a,h,Bool.false_eq_true,false_implies,and_true]
  · rw [a',max_le_iff,← h,← c.edge_iff L t]
    simp only [true_implies]
    constructor
    · rintro ⟨hr,hb⟩
      exact ⟨hr.trans (le_max_right _ _),hb⟩
    · rintro ⟨hr,hb⟩
      rw [SDval,max_eq_right hb] at hr
      exact ⟨hr,hb⟩

lemma sole_D (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.shareOnly s D id L T t false ↔ c.lines.winsD T L t := by
  simp only [shareOnly,Bool.not_false,c.out_D hL ht,c.out_R hL ht,not_le,Lines.winsD]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

lemma sole_R (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.shareOnly s D id L T t true ↔ c.lines.winsR T L t := by
  simp only [shareOnly,Bool.not_true,c.out_D hL ht,c.out_R hL ht,Lines.winsR]
  constructor
  · rintro ⟨h,hn⟩
    rcases h.lt_or_eq with h|h
    · exact Or.inl h
    have h' : ¬ (T = true → t ≤ c.lines.z) := fun e => hn ⟨h.ge,e⟩
    exact Or.inr ⟨by by_contra hb; exact h' fun e => absurd e hb,
      lt_of_not_ge (fun e => h' fun _ => e),h⟩
  · rintro (h|⟨h,hz,he⟩)
    · exact ⟨h.le,fun k => not_le.mpr h k.1⟩
    · exact ⟨he.le,fun k => not_le.mpr hz (k.2 h)⟩

/-- Per-economy iff. No choice of a new import share, no adjustment of
the debt share. The last disjunct is the exceptional unattained tie. -/
theorem fixed_reversal_iff (hL : 0 ≤ L) (T : Bool) :
    Changes (w.shareOnly s D id L T) 1 false ↔ c.lines.threshold T L := by
  constructor
  · intro hc
    have hd : D.φ0-D.κ < w.cash s w.xf :=
      lt_of_not_ge fun he => c.small he hL T hc
    obtain ⟨v,hv,h0,h⟩ := hc
    have hs := hv 0 1 (by decide) (by decide)
    have hD : w.shareOnly s D id L T (v 0) false := by simpa using h 0 (by decide)
    have hR : w.shareOnly s D id L T (v 1) true := by simpa using h 1 (by decide)
    exact c.lines.necessary hd h0 hs ((c.sole_D hL h0 T).mp hD)
      ((c.sole_R hL (h0.trans hs.le) T).mp hR)
  · intro h
    obtain ⟨t,s,ht,hs,hD,hR⟩ := c.lines.reversal h
    exact changes_one (r:=false) ht hs ((c.sole_D hL ht T).mpr hD)
      ((c.sole_R hL (ht.trans hs.le) T).mpr hR)

/-- Exact condition for a reversal gained solely by imposing priority. -/
theorem fixed_priority_gain (hL : 0 ≤ L) :
    Changes (w.shareOnly s D id L true) 1 false ∧ ¬ Changes (w.shareOnly s D id L false) 1 false ↔
      c.lines.δ = c.lines.B ∧ c.lines.Q c.lines.z = L ∧ L < c.lines.U := by
  rw [c.fixed_reversal_iff hL true,c.fixed_reversal_iff hL false]
  unfold Lines.threshold
  constructor
  · rintro ⟨⟨hδ,hU,h⟩,hn⟩
    rcases h with h|h|⟨_,h,k⟩
    · exact absurd ⟨hδ,hU,Or.inl h⟩ hn
    · exact absurd ⟨hδ,hU,Or.inr (Or.inl h)⟩ hn
    · exact ⟨h,k,hU⟩
  · rintro ⟨h,k,hU⟩
    refine ⟨⟨h.trans_lt c.lines.hJ,hU,Or.inr (Or.inr ⟨rfl,h,k⟩)⟩,?_⟩
    rintro ⟨_,_,h'|h'|h'⟩
    · exact absurd h' (not_lt.mpr h.ge)
    · exact absurd h' (not_lt.mpr k.ge)
    · exact Bool.false_ne_true h'.1

theorem fixed_exists (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    (∃ r, w.shareOut s D id L T t r) ↔ (T = true → c.lines.z < t → c.lines.Q t ≤ L) := by
  rw [Bool.exists_bool, c.out_R hL ht, c.out_D hL ht]
  constructor
  · rintro (⟨_,he⟩|h) hT hz
    · exact absurd (he hT) (not_le.mpr hz)
    · exact h
  · intro h
    rcases le_or_gt (c.lines.Q t) L with hq|hq
    · exact Or.inr hq
    exact Or.inl ⟨hq.le,fun hT => le_of_not_gt fun hz => not_le.mpr hq (h hT hz)⟩

theorem fixed_total (hL : 0 ≤ L) :
    (∀ t, 0 ≤ t → ∀ T, ∃ r, w.shareOut s D id L T t r) ↔
      c.lines.δ ≤ c.lines.B ∧ c.lines.Q c.lines.z ≤ L := by
  rw [←c.lines.no_gap_iff L]
  constructor
  · intro h t ht
    have h0 := c.lines.hu.trans (c.lines.huz.trans ht).le
    exact (c.fixed_exists hL h0 true).mp (h t h0 true) rfl ht
  · intro h t ht T
    exact (c.fixed_exists hL ht T).mpr fun _ hz => h t hz

include c in
theorem gain_total (hL : 0 ≤ L)
    (h : Changes (w.shareOnly s D id L true) 1 false)
    (k : ¬ Changes (w.shareOnly s D id L false) 1 false) :
    ∀ t, 0 ≤ t → ∀ T, ∃ r, w.shareOut s D id L T t r := by
  obtain ⟨e,f,_⟩ := (c.fixed_priority_gain hL).mp ⟨h,k⟩
  exact (c.fixed_total hL).mpr ⟨e.le,f.le⟩
end QR02.Oil.SCut

namespace QR02.Oil
variable (w : Oil) (s : Shares)

/-- Free trade carries no licence rent. The producer share is decisive. -/
theorem free_income :
    w.cash s w.xf = s.τ * (w.d*w.xf/2 + w.xf^2/8) := by
  unfold cash poly k Shares.h xf
  ring

def permitsReversal (D : Debtor) (V : ℝ) (u : Bool) : Prop :=
  ∃ θ, ∃ ht : θ ∈ Ioo (0:ℝ) 1, ∃ α ∈ Icc (0:ℝ) 1,
    Changes ((w.divide θ ht).shareOnly s D id (α*V) u) 1 false

/-- Priority repayment, no free-reply or repayment-opportunity premise. -/
theorem tau_test {D : Debtor} {V : ℝ} (hd : D.Regular) (hk : D.κ < D.φ0)
    (hv : 0 < V) :
    w.permitsReversal s D V true ↔
      D.Best true D.y0 ∧
      ¬ D.Best true (D.y0 + s.τ * (w.d*w.xf/2 + w.xf^2/8)) ∧
      D.φ0-D.κ < s.τ * (w.d*w.xf/2 + w.xf^2/8) := by
  rw [←w.free_income s]
  constructor
  · rintro ⟨θ,ht,α,ha,rev⟩
    let a := w.divide θ ht
    have hL := mul_nonneg ha.1 hv.le
    have hr := a.shared_regular s D id (α*V) hd monotone_id hL
    rw [share_only_eq,ite_eq_left rfl] at rev
    have hf : ¬ D.Best true (D.y0 + w.cash s w.xf) :=
      fun h => Game.priority_strictG_no_change hr hk h strictMono_id false rev
    have hn : D.φ0-D.κ < w.cash s w.xf :=
      lt_of_not_ge fun h => (Game.priority_small hr hf h).1 rev
    refine ⟨?_,hf,hn⟩
    obtain ⟨v,_,_,h⟩ := rev
    have orp : (a.shared s D id (α*V)).OnlyT (v 1) true := by
      simpa using h 1 (by decide)
    obtain ⟨x,hx⟩ := orp.1
    have hrx := (Game.admR_eq.mp hx.1).2
    have hfeas : D.Feasible false D.y0 := by
      have hh := Game.feasible_default hr (x:=0) ⟨le_rfl,a.xf_pos.le⟩
      change D.Feasible false (D.y0+a.cash s 0) at hh
      simpa only [a.cash_zero s,add_zero] using hh
    exact Game.best_down hr hk hrx
      (le_add_of_nonneg_right (a.cash_nonneg s hx.1.1)) hfeas
  · rintro ⟨h0,hf,hn⟩
    have he : ∃ x ∈ Icc (0:ℝ) w.xf, D.Best true (D.y0 + w.cash s x) :=
      ⟨0,⟨le_rfl,w.xf_pos.le⟩,by rwa [cash_zero,add_zero]⟩
    obtain ⟨b,c⟩ := make_scut hd hk hf he
    obtain ⟨θ,ht,α,ha,rev⟩ := c.reversal hn hv
    exact ⟨θ,ht,α,⟨ha.1.le,ha.2.le⟩,rev true⟩

theorem permit_invariance {s' : Shares} (he : s.τ = s'.τ) {D : Debtor} {V : ℝ}
    (hd : D.Regular) (hk : D.κ < D.φ0) (hv : 0 < V) :
    w.permitsReversal s D V true ↔ w.permitsReversal s' D V true := by
  rw [tau_test w s hd hk hv,tau_test w s' hd hk hv,he]
end QR02.Oil
