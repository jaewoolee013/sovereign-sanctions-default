import QR01Exist

/-!
# Q-R01, exact conditions when the payment due exceeds the date 0 cost of default

`φ0 < κ`: default leaves the debtor with more resources in the war period for given revenue. Repayment
then needs enough revenue. The *embargo test* asks what a debtor with oil revenue `κ - φ0` would do: after
repaying it has the same resources for the war as a defaulting debtor without any oil revenue.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- Strict version of `no_return`: if the sanctioning country loses claims by the other decision, then
the outcome cannot change from it to `r`. -/
theorem no_return_strict (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : g.D.Best r (g.res g.x0))
    (hL : g.claim (!r) < g.claim r) {η₁ η₂ : ℝ} (hη : 0 ≤ η₁) (h12 : η₁ < η₂)
    (o1 : g.Out η₁ (!r)) (o2 : g.Out η₂ r) : False := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  suffices H : ∃ z, g.Adm z r ∧ x1 ≤ z ∧ g.harm z r ≤ g.harm x1 (!r) by
    obtain ⟨z, hz, hxz, hhz⟩ := H
    have := b1 _ _ hz
    have s := h.S_mono a1.1 hz.1 hxz
    unfold pay at this
    nlinarith [mul_le_mul_of_nonneg_left hhz hη]
  rcases le_total (g.res x2) (g.res x1) with hm | hm
  · refine ⟨x1, ⟨a1.1, Debtor.best_up h.debtor hr a2.2 hm⟩, le_rfl, h.G_mono ?_⟩
    unfold Debtor.war; linarith
  · rcases le_total (g.res x2) (g.res g.x0) with hm0 | hm0
    · obtain ⟨z, hz, ez⟩ := exists_quantity h a1.1 (m := g.res x2) (by
        rw [uIcc_of_le (hm.trans hm0)]; exact ⟨hm, hm0⟩)
      refine ⟨z, ⟨⟨a1.1.1.trans hz.1, hz.2⟩, by rw [ez]; exact a2.2⟩, hz.1, ?_⟩
      unfold harm at hH ⊢
      rwa [ez]
    · exact ⟨g.x0, ⟨mem_x0 h, h0⟩, a1.1.2, (h.G_mono (war_mono hm0)).trans hH⟩

/-- Extra assumptions for exact conditions: no oil revenue under a full embargo, strictly increasing and
continuous damage, continuous oil surplus and a positive value of claims. -/
structure Sharp (g : Game) : Prop where
  reg : g.Regular
  ρ_zero : g.ρ 0 = 0
  S_cont : ContinuousOn g.S (Icc 0 g.x0)
  G_strict : StrictMono g.G
  G_cont : Continuous g.G
  L_pos : 0 < g.L

/-- The embargo test: with oil revenue `κ - φ0` the debtor is willing to repay. -/
def Passes (g : Game) : Prop := g.D.Best true (g.D.y0 + (g.D.κ - g.D.φ0))

lemma zero_mem (h : g.Regular) : (0 : ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩

lemma now_lt (hκ : g.D.φ0 < g.D.κ) : g.D.now (!true) < g.D.now true := by
  simpa [Debtor.now] using hκ

lemma harm_false_ge (h : g.Sharp) {x : ℝ} (hx : x ∈ Icc 0 g.x0) : g.harm 0 false ≤ g.harm x false := by
  refine h.reg.G_mono ?_
  have := h.reg.ρ_nonneg x hx
  unfold Debtor.war res
  rw [h.ρ_zero]; linarith

/-- If the debtor fails the embargo test, a full embargo makes it default, and it is left with fewer
resources than any repaying debtor. -/
lemma embargo (h : g.Sharp) (hκ : g.D.φ0 < g.D.κ) (hE : ¬ g.Passes) :
    g.Adm 0 false ∧ ∀ x, g.Adm x true → g.harm 0 false < g.harm x true := by
  have key : ∀ m, g.D.Best true m → g.D.y0 + (g.D.κ - g.D.φ0) < m := fun m hm => by
    by_contra hc
    exact hE (Debtor.best_up h.reg.debtor (now_lt hκ) hm (not_lt.1 hc))
  constructor
  · refine (adm_nonempty h.reg 0 (zero_mem h.reg)).resolve_left fun a => ?_
    have := key _ a.2
    unfold res at this
    rw [h.ρ_zero] at this
    linarith
  · intro x hx
    refine h.G_strict ?_
    have := key _ hx.2
    unfold Debtor.war Debtor.now
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have e : g.res 0 = g.D.y0 := by unfold res; rw [h.ρ_zero]; ring
    rw [e]; linarith

/-- If the debtor fails the embargo test, default is the only optimal outcome for large weights. -/
lemma eventually_default (h : g.Sharp) (hκ : g.D.φ0 < g.D.κ) (hE : ¬ g.Passes) :
    ∃ N, 0 ≤ N ∧ ∀ η, N < η → g.Only η false := by
  obtain ⟨a0, hlt⟩ := embargo h hκ hE
  -- repayment outcomes form a compact set, so the difference in harm is bounded away from zero
  have : ∃ δ > 0, ∀ x, g.Adm x true → g.harm 0 false + δ ≤ g.harm x true := by
    rcases {x | g.Adm x true}.eq_empty_or_nonempty with e | n
    · exact ⟨1, one_pos, fun x hx => by
        have : x ∈ {x | g.Adm x true} := hx
        rw [e] at this; exact this.elim⟩
    · have c : ContinuousOn (fun x => g.harm x true) {x | g.Adm x true} :=
        (h.G_cont.comp_continuousOn ((res_cont h.reg).sub continuousOn_const)).mono fun x hx => hx.1
      obtain ⟨z, hz, hm⟩ := (repay_compact h.reg).exists_isMinOn n c
      exact ⟨_, sub_pos.2 (hlt z hz), fun x hx => by have : g.harm z true ≤ g.harm x true := hm hx; linarith⟩
  obtain ⟨δ, hδ, hd⟩ := this
  obtain ⟨N, hN⟩ : ∃ N, N = (g.S g.x0 + g.L - g.S 0) / δ := ⟨_, rfl⟩
  have s0 := h.reg.S_mono (zero_mem h.reg) (mem_x0 h.reg) h.reg.x0_nonneg
  have hN0 : 0 ≤ N := by rw [hN]; exact div_nonneg (by linarith [h.reg.L_nonneg]) hδ.le
  refine ⟨N, hN0, fun η hη => ?_⟩
  have hno : ¬ g.Out η true := by
    rintro ⟨x, hx, hb⟩
    have h1 := hb _ _ a0
    have h2 := hd x hx
    have h3 := h.reg.S_mono hx.1 (mem_x0 h.reg) hx.1.2
    rw [hN, div_lt_iff₀ hδ] at hη
    have hη0 : 0 < η := by
      by_contra hc
      nlinarith [h.L_pos, not_lt.1 hc]
    unfold pay claim at h1
    simp only [Bool.false_eq_true, ite_false, ite_true] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hη0.le]
  exact ⟨(exists_opt h.reg h.S_cont h.G_cont (hN0.trans hη.le)).resolve_left hno, hno⟩

/-- **Exact classification, debtor that repays without sanctions.** If it passes the embargo test,
every optimal sanction leaves the debt honoured, whatever the weight. If it fails the test, there is one
threshold: repayment is the only optimal outcome below it and default the only one above it. -/
theorem free_repay (h : g.Sharp) (hκ : g.D.φ0 < g.D.κ) (h0 : g.D.Best true (g.res g.x0)) :
    (g.Passes → ∀ η, 0 ≤ η → g.Only η true) ∧
    (¬ g.Passes → ∃ ηs > 0, (∀ η, 0 ≤ η → η < ηs → g.Only η true) ∧ (∀ η, ηs < η → g.Only η false) ∧
      g.Out ηs true ∧ g.Out ηs false) := by
  have hcl : g.claim (!true) < g.claim true := by simpa [claim] using h.L_pos
  have back : ∀ {η₁ η₂}, 0 ≤ η₁ → η₁ < η₂ → g.Out η₂ true → g.Only η₁ true := by
    intro η₁ η₂ h1 h12 h2
    have hno : ¬ g.Out η₁ false := fun h3 => no_return_strict h.reg (now_lt hκ) h0 hcl h1 h12 h3 h2
    exact ⟨(exists_opt h.reg h.S_cont h.G_cont h1).resolve_right hno, hno⟩
  constructor
  · intro hE η hη
    have hno : ¬ g.Out η false := by
      rintro ⟨x, hx, hb⟩
      -- a repaying debtor at least as poor, reached at a larger quantity
      suffices H : ∃ z, g.Adm z true ∧ x ≤ z ∧ g.harm z true ≤ g.harm x false by
        obtain ⟨z, hz, hxz, hhz⟩ := H
        have := hb _ _ hz
        have s := h.reg.S_mono hx.1 hz.1 hxz
        unfold pay claim at this
        simp only [Bool.false_eq_true, ite_false, ite_true] at this
        nlinarith [mul_le_mul_of_nonneg_left hhz hη, h.L_pos]
      have hρ := h.reg.ρ_nonneg x hx.1
      obtain ⟨m, hm⟩ : ∃ m, m = g.D.y0 + (g.D.κ - g.D.φ0) := ⟨_, rfl⟩
      have hEm : g.D.Best true m := by rw [hm]; exact hE
      rcases le_total m (g.res x) with c | c
      · refine ⟨x, ⟨hx.1, Debtor.best_up h.reg.debtor (now_lt hκ) hEm c⟩, le_rfl, h.reg.G_mono ?_⟩
        unfold Debtor.war Debtor.now
        simp only [Bool.false_eq_true, ite_false, ite_true]; linarith
      · rcases le_total m (g.res g.x0) with c0 | c0
        · obtain ⟨z, hz, ez⟩ := exists_quantity h.reg hx.1 (m := m) (by rw [uIcc_of_le (c.trans c0)]; exact ⟨c, c0⟩)
          refine ⟨z, ⟨⟨hx.1.1.trans hz.1, hz.2⟩, by rw [ez]; exact hEm⟩, hz.1, h.reg.G_mono ?_⟩
          rw [ez, hm]
          unfold Debtor.war Debtor.now res
          simp only [Bool.false_eq_true, ite_false, ite_true]; linarith
        · refine ⟨g.x0, ⟨mem_x0 h.reg, h0⟩, hx.1.2, h.reg.G_mono ?_⟩
          rw [hm] at c0
          unfold Debtor.war Debtor.now
          simp only [Bool.false_eq_true, ite_false, ite_true]
          unfold res at c0 ⊢
          linarith
    exact ⟨(exists_opt h.reg h.S_cont h.G_cont hη).resolve_right hno, hno⟩
  · intro hE
    obtain ⟨N, hN0, hN⟩ := eventually_default h hκ hE
    have only0 : g.Only 0 true := by
      have hno : ¬ g.Out 0 false := by
        rintro ⟨x, hx, hb⟩
        have := hb _ _ ⟨mem_x0 h.reg, h0⟩
        have s := h.reg.S_mono hx.1 (mem_x0 h.reg) hx.1.2
        unfold pay claim at this
        simp only [Bool.false_eq_true, ite_false, ite_true] at this
        linarith [h.L_pos]
      exact ⟨(exists_opt h.reg h.S_cont h.G_cont le_rfl).resolve_right hno, hno⟩
    obtain ⟨A, hA⟩ : ∃ A, A = {η : ℝ | 0 ≤ η ∧ g.Out η true} := ⟨_, rfl⟩
    have ne : A.Nonempty := ⟨0, by rw [hA]; exact ⟨le_rfl, only0.1⟩⟩
    have bd : BddAbove A := ⟨N, fun η hη => by
      rw [hA] at hη
      by_contra hc
      exact (hN η (not_le.1 hc)).2 hη.2⟩
    have below : ∀ η, 0 ≤ η → η < sSup A → g.Only η true := by
      intro η hη hlt
      obtain ⟨η', hη', h2⟩ := exists_lt_of_lt_csSup ne hlt
      rw [hA] at hη'
      exact back hη h2 hη'.2
    have above : ∀ η, sSup A < η → g.Only η false := by
      intro η hlt
      have hη : 0 ≤ η := (le_csSup bd (by rw [hA]; exact ⟨le_rfl, only0.1⟩)).trans hlt.le
      have hno : ¬ g.Out η true := fun ho => absurd (le_csSup bd (by rw [hA]; exact ⟨hη, ho⟩)) (not_le.2 hlt)
      exact ⟨(exists_opt h.reg h.S_cont h.G_cont hη).resolve_left hno, hno⟩
    have pos : 0 < sSup A := by
      obtain ⟨ε, hε, he⟩ := only_open h.reg h.S_cont h.G_cont h.L_pos le_rfl only0
      have := le_csSup bd (a := ε / 2) (by
        rw [hA]; exact ⟨by linarith, (he (ε / 2) (by linarith) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)).1⟩)
      linarith
    refine ⟨sSup A, pos, below, above, ?_, ?_⟩
    · by_contra hno
      have ho : g.Only (sSup A) false := ⟨(exists_opt h.reg h.S_cont h.G_cont pos.le).resolve_left hno, hno⟩
      obtain ⟨ε, hε, he⟩ := only_open h.reg h.S_cont h.G_cont h.L_pos pos.le ho
      obtain ⟨t, ht⟩ : ∃ t, t = max 0 (sSup A - ε / 2) := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by rw [ht]; exact le_max_left _ _
      have t1 : t < sSup A := by rw [ht]; exact max_lt pos (by linarith)
      have t2 : sSup A - ε / 2 ≤ t := by rw [ht]; exact le_max_right _ _
      exact (he t t0 (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)).2 (below t t0 t1).1
    · by_contra hno
      have ho : g.Only (sSup A) true := ⟨(exists_opt h.reg h.S_cont h.G_cont pos.le).resolve_right hno, hno⟩
      obtain ⟨ε, hε, he⟩ := only_open h.reg h.S_cont h.G_cont h.L_pos pos.le ho
      exact (above (sSup A + ε / 2) (by linarith)).2
        (he (sSup A + ε / 2) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).1

end Game

end QR01
