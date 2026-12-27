import QR02SwitchSlope

/-!
A negative control for the exact low tie. Replacing the strict low-default
test by weak default alone loses the exclusion D→R. The ordinary primitive
test uses ¬Low and does not include this case.
-/
open Set QR01 QR01.Bent
namespace QR02.MirrorCheck

noncomputable def pars : Bent := ⟨3,2,2,2/7⟩
noncomputable def jump (w : ℝ) : ℝ := if w ≤ 3 then 0 else 1
noncomputable def W : World := {pars.flat with G := jump}
noncomputable abbrev g := W.game 3

lemma ok : pars.Ok := by constructor <;> norm_num [pars]

lemma reg : W.Regular 1 3 1 := by
  have h := flat_regular ok
  refine ⟨h.debtor,h.cost_convex,h.cost_cont,h.cost_zero,h.others,
    ⟨h.free.price,h.free.quantity,h.free.supply,h.free.buys,h.free.clear⟩,
    h.free_unique,h.purchase,h.absorb,?_,h.α_nonneg,h.debt_nonneg⟩
  change Monotone jump
  intro a b hab
  unfold jump
  split_ifs <;> linarith

lemma repay {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : g.AdmT x true ↔ rv x ≤ 2 :=
  flat_adm ok hx true

lemma default {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : g.AdmT x false ↔ 2 < rv x := by
  constructor
  · intro h
    exact lt_of_not_ge fun hle => (Game.admD_eq.mp h).2 ((repay hx).mpr hle).2
  · intro h
    exact Game.admD_eq.mpr ⟨hx,fun hr => h.not_ge ((repay hx).mp ⟨hx,hr⟩)⟩

lemma payD (η : ℝ) {x : ℝ} (hx : g.AdmT x false) :
    g.pay η x false = 1 + rv x - η := by
  have hp := (default hx.1).mp hx
  have hv : g.ρ x = rv x := flat_revenue ok hx.1
  have hs : g.S x = 1 + rv x := flat_surplus ok hx.1
  unfold Game.pay Game.harm Game.res
  rw [hv,hs]
  change 1 + rv x + 0 - η * jump (3 + 1 + rv x - 3) = _
  rw [jump,ite_eq_right (by linarith : ¬3+1+rv x-3 ≤ 3)]
  ring

lemma payR (η : ℝ) {x : ℝ} (hx : g.AdmT x true) :
    g.pay η x true = 1 + rv x + 1/2 - η * (if rv x ≤ 0 then 0 else 1) := by
  have hv : g.ρ x = rv x := flat_revenue ok hx.1
  have hs : g.S x = 1 + rv x := flat_surplus ok hx.1
  unfold Game.pay Game.harm Game.res
  rw [hv,hs]
  change 1 + rv x + (2/7)*(3 + -2 + 1/2*(3/2)) - η * jump (3 + 1 + rv x - (3 + -2)) = _
  have he : 3 + 1 + rv x - (3 + -2) ≤ 3 ↔ rv x ≤ 0 := by constructor <;> intro hh <;> linarith
  simp only [jump,he]
  ring

lemma labels (η : ℝ) :
    (g.OutT η false ↔ η ≤ 5/2) ∧ (g.OutT η true ↔ 5/2 ≤ η) := by
  have h0 : g.AdmT 0 true := (repay (by norm_num)).mpr (by norm_num [rv])
  have h3 : g.AdmT 3 false := (default (by norm_num)).mpr (by norm_num [rv])
  have e0 : g.pay η 0 true = 3/2 := by rw [payR η h0]; norm_num [rv]
  have e3 : g.pay η 3 false = 4-η := by rw [payD η h3]; norm_num [rv]
  have ubD : ∀ x, g.AdmT x false → g.pay η x false ≤ 4-η := by
    intro x hx
    rw [payD η hx]
    linarith [(rv_mem hx.1).2]
  have ubR : ∀ x, g.AdmT x true → g.pay η x true ≤ 3/2 ∨ g.pay η x true ≤ 7/2-η := by
    intro x hx
    rw [payR η hx]
    split_ifs with hh
    · left; linarith
    · right; linarith [(repay hx.1).mp hx]
  constructor
  · constructor
    · rintro ⟨x,hx,hm⟩
      linarith [hm _ _ h0,ubD x hx]
    · intro h
      refine ⟨3,h3,fun y r hy => ?_⟩
      cases r
      · linarith [ubD y hy]
      · rcases ubR y hy with h1|h1 <;> linarith
  · constructor
    · rintro ⟨x,hx,hm⟩
      rcases ubR x hx with h1|h1 <;> linarith [hm _ _ h3]
    · intro h
      refine ⟨0,h0,fun y r hy => ?_⟩
      cases r
      · linarith [ubD y hy]
      · rcases ubR y hy with h1|h1 <;> linarith

theorem counter :
    W.Regular 1 3 1 ∧ W.D.κ < W.D.φ0 ∧ ¬W.Free 1 3 true ∧ g.Falling ∧
    ¬W.High 1 3 ∧ W.Low ∧ W.D.Best false (W.D.y0 + (W.D.φ0-W.D.κ)) ∧
    (∀ η, 0 ≤ η → ∃ r q p x z, W.OptT η q p x z r) ∧ Changes W.OnlyT 1 false ∧
      ¬g.MirrorLow := by
  have hf : ¬W.Free 1 3 true := flat_not_free ok (by norm_num [pars])
  have hk : W.D.κ < W.D.φ0 := by show (3:ℝ)+ -2 < 3; norm_num
  have hh : W.D.y0 + (1*3 - W.C 3) - (W.D.φ0-W.D.κ) = pars.lin.debtor.y0+1 := by
    show (3:ℝ)+1+(1*3-0)-(3-(3+ -2)) = 3+1+1
    norm_num
  have he : W.D.y0 + (W.D.φ0-W.D.κ) = pars.lin.debtor.y0+2 := by
    show (3:ℝ)+1+(3-(3+ -2)) = 3+1+2
    norm_num
  have hH : W.D.Best true (pars.lin.debtor.y0+1) :=
    (Lin.best_iff (lin_ok ok) (v:=1) (by norm_num) true).mpr (by norm_num [lin,pars])
  have hp : Changes g.OnlyT 1 false := by
    refine changes_one le_rfl (by norm_num : (0:ℝ)<3) ?_ ?_
    · exact ⟨(labels 0).1.mpr (by norm_num), fun h => by linarith [(labels 0).2.mp h]⟩
    · exact ⟨(labels 3).2.mpr (by norm_num), fun h => by linarith [(labels 3).1.mp h]⟩
  have hm : g.Falling := ⟨(flat_constant ok).2.ρ_mono,(flat_constant ok).2.slope⟩
  refine ⟨reg,hk,hf,hm,?_,?_,?_,?_,(World.changesT_iff reg _ _).mpr hp,?_⟩
  · rw [World.High,hh]
    intro h
    have := (Lin.best_iff (lin_ok ok) (v:=1) (by norm_num) false).mp h
    norm_num [lin,pars] at this
  · rw [World.Low,he]
    exact (Lin.best_iff (lin_ok ok) (v:=2) (by norm_num) true).mpr (by norm_num [lin,pars])
  · rw [he]
    exact (Lin.best_iff (lin_ok ok) (v:=2) (by norm_num) false).mpr (by norm_num [lin,pars])
  · intro η _
    apply (World.existsT_iff reg η).mpr
    rcases le_total η (5/2) with h|h
    · exact ⟨false,(labels η).1.mpr h⟩
    · exact ⟨true,(labels η).2.mpr h⟩
  · intro hM
    have htop : g.D.Best true (g.res g.x0 - (g.D.φ0-g.D.κ)) := by
      have eq : g.res g.x0 = W.D.y0+(1*3-W.C 3) := by
        show W.D.y0+(W.price 3*3-W.C 3) = _
        rw [World.price_free reg]
      rw [eq,show g.D = W.D from rfl,hh]
      exact hH
    exact (Game.fallingT (World.game_regular reg) hm hk
      (fun ht => hf ((World.free_iff reg true).mp ht))).2.2.2 htop hM hp

end QR02.MirrorCheck
