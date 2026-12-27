import QR02FixedLines

/-! Exact D-only to R-only changes for a fixed pair of import and debt shares. -/
noncomputable section
open Set QR01
namespace QR02.Oil.Cut
variable {w : Oil} {D : Debtor} {b L t : ℝ} (c : w.Cut D b)

lemma surplus_ratio {x : ℝ} (hx : x ≤ w.xf) :
    (w.θ/2 * w.ratio x) * w.revenue x = w.surplus x := by
  rw [mul_assoc,w.ratio_id hx]
  unfold surplus
  ring

/-- Raw monetary units, without the positive rescaling by 2/θ. -/
def lines : Lines where
  a := w.surplus b
  A := w.surplus w.xf
  B := w.revenue b
  J := w.revenue w.xf
  δ := D.φ0-D.κ
  u := w.θ/2*w.ratio b
  z := (w.surplus w.xf-w.surplus b)/(w.revenue w.xf-w.revenue b)
  hu := mul_nonneg (half_pos w.hθ).le (div_nonneg c.hb.1 (w.denom_pos c.hb.2).le)
  huz := by
    rw [lt_div_iff₀ (sub_pos.mpr c.fiscal_lt),mul_sub,surplus_ratio c.hb.2]
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (w.ratio_lt c.below) (half_pos w.hθ)) (w.revenue_positive w.xf_pos le_rfl)
    rw [surplus_ratio le_rfl] at h
    linarith
  hB := w.revenue_nonneg c.hb
  hJ := c.fiscal_lt
  ea := surplus_ratio c.hb.2
  ez := div_mul_cancel₀ _ (sub_pos.mpr c.fiscal_lt).ne'

lemma left_score (w : Oil) (D : Debtor) (L t x : ℝ) :
    (w.game D id L).pay t x true =
      (L - t*(D.y0-D.κ)) + (w.surplus x - w.revenue x*t) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,
    game,id_eq,ite_true]
  ring

lemma right_score (w : Oil) (D : Debtor) (L t x : ℝ) :
    (w.game D id L).pay t x false =
      ((D.φ0-D.κ)*t - t*(D.y0-D.κ)) + (w.surplus x - w.revenue x*t) := by
  simp only [Game.pay,Game.claim,Game.harm,Debtor.war,Debtor.now,Game.res,
    game,id_eq,Bool.false_eq_true,ite_false]
  ring

lemma max_shift (x y z : ℝ) : max (x+y) (x+z) = x + max y z := by
  rcases le_total y z with h|h
  · rw [max_eq_right (show x+y ≤ x+z by linarith),max_eq_right h]
  · rw [max_eq_left (show x+z ≤ x+y by linarith),max_eq_left h]

lemma difference (L t : ℝ) :
    w.Dval D L b t - w.Rval D L b t = c.lines.Q t - L := by
  have hs : w.surplus 0 = 0 := by simp [surplus]
  simp only [Dval,Rval,left_score,right_score,w.revenue_zero,hs,zero_mul,
    sub_zero,max_shift,Lines.Q,lines]
  ring

lemma edge_iff (L t : ℝ) :
    (w.game D id L).pay t b false ≤ (w.game D id L).pay t w.xf false ↔
      t ≤ c.lines.z := by
  rw [← c.lines.db_le t,right_score,right_score]
  change _ ↔ w.surplus b - w.revenue b*t ≤ w.surplus w.xf - w.revenue w.xf*t
  constructor <;> intro <;> linarith

lemma out_R (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.out D id L T t true ↔ c.lines.Q t ≤ L := by
  obtain ⟨a,_,b',_⟩ := c.formulas hL ht
  have e := c.difference L t
  cases T
  · rw [a]
    constructor <;> intro <;> linarith
  · rw [b']
    constructor <;> intro <;> linarith

lemma out_D (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.out D id L T t false ↔ L ≤ c.lines.Q t ∧ (T = true → t ≤ c.lines.z) := by
  obtain ⟨_,a,_,a'⟩ := c.formulas hL ht
  have e := c.difference L t
  have h : w.Rval D L b t ≤ w.Dval D L b t ↔ L ≤ c.lines.Q t := by
    constructor <;> intro <;> linarith
  cases T
  · simp only [a,h,Bool.false_eq_true,false_implies,and_true]
  · rw [a',max_le_iff,← h,← c.edge_iff L t]
    simp only [true_implies]
    constructor
    · rintro ⟨hr,hb⟩
      exact ⟨hr.trans (le_max_right _ _),hb⟩
    · rintro ⟨hr,hb⟩
      rw [Dval,max_eq_right hb] at hr
      exact ⟨hr,hb⟩

lemma sole_D (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.only D id L T t false ↔ c.lines.winsD T L t := by
  simp only [only,Bool.not_false,c.out_D hL ht,c.out_R hL ht,not_le,Lines.winsD]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

lemma sole_R (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    w.only D id L T t true ↔ c.lines.winsR T L t := by
  simp only [only,Bool.not_true,c.out_D hL ht,c.out_R hL ht,Lines.winsR]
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
    Changes (w.only D id L T) 1 false ↔ c.lines.threshold T L := by
  constructor
  · intro hc
    have hd : D.φ0-D.κ < w.revenue w.xf :=
      lt_of_not_ge fun he => c.small he hL T hc
    obtain ⟨v,hv,h0,h⟩ := hc
    have hs := hv 0 1 (by decide) (by decide)
    have hD : w.only D id L T (v 0) false := by simpa using h 0 (by decide)
    have hR : w.only D id L T (v 1) true := by simpa using h 1 (by decide)
    exact c.lines.necessary hd h0 hs ((c.sole_D hL h0 T).mp hD)
      ((c.sole_R hL (h0.trans hs.le) T).mp hR)
  · intro h
    obtain ⟨t,s,ht,hs,hD,hR⟩ := c.lines.reversal h
    exact changes_one (r:=false) ht hs ((c.sole_D hL ht T).mpr hD)
      ((c.sole_R hL (ht.trans hs.le) T).mpr hR)

/-- Exact condition for a reversal gained solely by imposing priority. -/
theorem fixed_priority_gain (hL : 0 ≤ L) :
    Changes (w.only D id L true) 1 false ∧ ¬ Changes (w.only D id L false) 1 false ↔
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

end QR02.Oil.Cut
