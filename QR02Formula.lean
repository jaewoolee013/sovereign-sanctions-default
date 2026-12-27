import QR02Endpoints
noncomputable section
open Set QR01
namespace QR02.Oil

def Rval (w : Oil) (D : Debtor) (L b η : ℝ) : ℝ :=
  max ((w.game D id L).pay η 0 true) ((w.game D id L).pay η b true)
def Dval (w : Oil) (D : Debtor) (L b η : ℝ) : ℝ :=
  max ((w.game D id L).pay η b false) ((w.game D id L).pay η w.xf false)

namespace Cut
variable {w : Oil} {D : Debtor} {L b η : ℝ} (c : w.Cut D b)
include c

lemma value_R (he : 0 ≤ η) :
    (w.game D id L).Out η true ↔ w.Dval D L b η ≤ w.Rval D L b η := by
  constructor
  · rintro ⟨x,ha,hx⟩
    exact le_trans (max_le (hx _ _ (c.db L)) (hx _ _ (c.df L))) (c.upper_R he ha)
  · intro h
    obtain ⟨x,hx,eq⟩ : ∃ x, (w.game D id L).Adm x true ∧
        w.Rval D L b η = (w.game D id L).pay η x true := by
      rcases max_choice ((w.game D id L).pay η 0 true) ((w.game D id L).pay η b true) with e|e
      · exact ⟨_, c.r0 L, e⟩
      · exact ⟨_, c.rf L, e⟩
    refine ⟨x,hx,fun y r hy => ?_⟩
    rw [←eq]; cases r
    · exact le_trans (c.upper_D he hy) h
    · exact c.upper_R he hy

lemma value_D (he : 0 ≤ η) :
    (w.game D id L).Out η false ↔ w.Rval D L b η ≤ w.Dval D L b η := by
  constructor
  · rintro ⟨x,ha,hx⟩
    exact le_trans (max_le (hx _ _ (c.r0 L)) (hx _ _ (c.rf L))) (c.upper_D he ha)
  · intro h
    obtain ⟨x,hx,eq⟩ : ∃ x, (w.game D id L).Adm x false ∧
        w.Dval D L b η = (w.game D id L).pay η x false := by
      rcases max_choice ((w.game D id L).pay η b false) ((w.game D id L).pay η w.xf false) with e|e
      · exact ⟨_, c.db L, e⟩
      · exact ⟨_, c.df L, e⟩
    refine ⟨x,hx,fun y r hy => ?_⟩
    rw [←eq]; cases r
    · exact c.upper_D he hy
    · exact le_trans (c.upper_R he hy) h

lemma value_RT (hL : 0 ≤ L) (he : 0 ≤ η) :
    (w.game D id L).OutT η true ↔ w.Dval D L b η ≤ w.Rval D L b η := by
  have reg := w.game_regular c.debtor monotone_id hL
  rw [← c.value_R he]
  exact exists_congr fun _ => ⟨Game.optT_to_opt_free_D reg w.surplus_cont.continuousOn
    continuous_id c.free he,Game.optR_to_priority reg⟩

lemma value_DT (hL : 0 ≤ L) (he : 0 ≤ η) :
    (w.game D id L).OutT η false ↔
      max (w.Rval D L b η) ((w.game D id L).pay η b false) ≤ (w.game D id L).pay η w.xf false := by
  have reg := w.game_regular c.debtor monotone_id hL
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
    (w.out D id L false η true ↔ w.Dval D L b η ≤ w.Rval D L b η) ∧
    (w.out D id L false η false ↔ w.Rval D L b η ≤ w.Dval D L b η) ∧
    (w.out D id L true η true ↔ w.Dval D L b η ≤ w.Rval D L b η) ∧
    (w.out D id L true η false ↔
      max (w.Rval D L b η) ((w.game D id L).pay η b false) ≤ (w.game D id L).pay η w.xf false) := by
  simp only [out_original,out_priority]
  exact ⟨c.value_R he,c.value_D he,c.value_RT hL he,c.value_DT hL he⟩

theorem missing_formula (hL : 0 ≤ L) (he : 0 ≤ η) :
    (¬ ∃ r, w.out D id L true η r) ↔
    max (w.Rval D L b η) ((w.game D id L).pay η w.xf false) < (w.game D id L).pay η b false := by
  rw [Bool.exists_bool, out_priority, out_priority, c.value_RT hL he, c.value_DT hL he]
  unfold Dval
  simp only [max_lt_iff,max_le_iff,not_or,not_and,not_le]
  grind

theorem two_linear (hL : 0 ≤ L) :
    ¬ Changes (w.only D id L true) 2 false ∧ ∀ r, ¬ Changes (w.only D id L true) 3 r := by
  rw [only_priority]
  refine ⟨c.no_DRD hL,fun r h => ?_⟩
  cases r
  · exact c.no_DRD hL (h.mono (by decide))
  · exact c.no_DRD hL h.tail
end Cut
end QR02.Oil
