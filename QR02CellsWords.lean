import QR02Cells
import QR02Finer

noncomputable section
open Set QR01 QR02.Switch
namespace QR02.Oil.Cells
open Ex
abbrev H (D : Debtor) : Prop :=
  D.Best false (D.y0 + w.revenue w.xf - (D.φ0-D.κ))
abbrev K (D : Debtor) : Prop := D.Best true (D.y0 + (D.φ0-D.κ))

namespace Valid
variable {b δ L η : ℝ} (v : Valid b δ L)
include v

lemma exists_all (η : ℝ) (he : 0 ≤ η) (u : Bool) :
    ∃ r, w.out (debt b δ L) (damage b) L u η r := by
  obtain ⟨⟨r,x,h⟩,a⟩ := v.all η he
  refine ⟨r,?_⟩
  cases u
  · rw [out_original]
    exact ⟨x,(a _ _).mpr h⟩
  · rw [out_priority]
    exact ⟨x,h⟩

lemma both {n : ℕ} {r : Bool} (word : Changes (actual b δ L).Only n r)
    (u : Bool) : Changes (w.only (debt b δ L) (damage b) L u) n r := by
  cases u
  · rw [only_original]; exact word
  · rw [only_priority]
    exact Game.priority_word word (fun η he => (v.all η he).2)

lemma cert {x : ℝ} {r : Bool} (he : 0 ≤ η) (ha : (lin b δ L).Adm x r)
    (h : ∀ y, (lin b δ L).Adm y (!r) →
      (lin b δ L).pay η y (!r) < (lin b δ L).pay η x r - η*(1/100)) :
    (actual b δ L).Only η r := by
  have hn : ¬ (actual b δ L).Out η (!r) := by
    rintro ⟨y,hy⟩
    have h1 := hy.2 _ _ ha
    have h2 := Game.tune_pay (g:=lin b δ L) rfl (show (0:ℝ) < 1/100 by norm_num)
      he (1+w.revenue b)
    exact (h _ hy.1).not_ge (((h2 x r).1.trans h1).trans (h2 y (!r)).2)
  obtain ⟨⟨s,y,hy⟩,a⟩ := v.all η he
  have o : (actual b δ L).Out η s := ⟨y,(a _ _).mpr hy⟩
  refine ⟨?_,hn⟩
  cases s <;> cases r <;> first | exact o | exact (hn o).elim

lemma certR {x : ℝ} (he : 0 ≤ η) (ha : (lin b δ L).Adm x true)
    (h : w.Dval (debt b δ L) L b η < (lin b δ L).pay η x true - η*(1/100)) :
    (actual b δ L).Only η true :=
  v.cert he ha (fun _ hy => lt_of_le_of_lt (v.cut.upper_D he hy) h)

lemma certD {x : ℝ} (he : 0 ≤ η) (ha : (lin b δ L).Adm x false)
    (h : w.Rval (debt b δ L) L b η < (lin b δ L).pay η x false - η*(1/100)) :
    (actual b δ L).Only η false :=
  v.cert he ha (fun _ hy => lt_of_le_of_lt (v.cut.upper_R he hy) h)

lemma bound (u : Bool) :
    let O := w.only (debt b δ L) (damage b) L u
    (H (debt b δ L) → ¬ Changes O 2 true) ∧
    (K (debt b δ L) → ¬ Changes O 2 false) ∧
    (H (debt b δ L) → K (debt b δ L) → ¬ Changes O 1 true) :=
  w.full_finer _ _ _ v.cut.debtor (strict b).monotone v.hl.le v.cut.cost v.cut.free u

end Valid

lemma vRDR : Valid 2 20 (31/10) := by constructor <;> norm_num
lemma vDRD : Valid 1 20 2 := by constructor <;> norm_num
lemma vDR : Valid 2 10 2 := by constructor <;> norm_num

theorem wordRDR : Changes (actual 2 20 (31/10)).Only 2 true := by
  refine changes_two (a:=0) (b:=1/27) (c:=1) le_rfl (by norm_num) (by norm_num)
    (vRDR.certR le_rfl (vRDR.cut.rf _) ?_)
    (vRDR.certD (by norm_num) (vRDR.cut.df _) ?_)
    (vRDR.certR (by norm_num) (vRDR.cut.r0 _) ?_)
  all_goals norm_num [Dval,Rval,max_lt_iff,lin,Game.pay,Game.claim,Game.harm,
    Game.res,Debtor.war,Debtor.now,game,debt,Lin.debtor,loan,xf_eq,surplus_eq,revenue_eq]

theorem wordDRD : Changes (actual 1 20 2).Only 2 false := by
  refine changes_two (a:=0) (b:=1/8) (c:=1) le_rfl (by norm_num) (by norm_num)
    (vDRD.certD le_rfl (vDRD.cut.df _) ?_)
    (vDRD.certR (by norm_num) (vDRD.cut.r0 _) ?_)
    (vDRD.certD (by norm_num) (vDRD.cut.db _) ?_)
  all_goals norm_num [Dval,Rval,max_lt_iff,lin,Game.pay,Game.claim,Game.harm,
    Game.res,Debtor.war,Debtor.now,game,debt,Lin.debtor,loan,xf_eq,surplus_eq,revenue_eq]

theorem wordDR : Changes (actual 2 10 2).Only 1 false := by
  refine changes_one (a:=0) (b:=1) le_rfl (by norm_num)
    (vDR.certD le_rfl (vDR.cut.df _) ?_)
    (vDR.certR (by norm_num) (vDR.cut.r0 _) ?_)
  all_goals norm_num [Dval,Rval,max_lt_iff,lin,Game.pay,Game.claim,Game.harm,
    Game.res,Debtor.war,Debtor.now,game,debt,Lin.debtor,loan,xf_eq,surplus_eq,revenue_eq]

end QR02.Oil.Cells
