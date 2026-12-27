import QR01Falling

/-!
# Q-R01, the surplus gained per unit of the exporter's revenue moves in one direction

`Falling` treats the case in which it falls with the quantity. Here it rises (concave total demand with rising revenue is a special case of this shape). In both cases there are at
most three changes, with opposite longest patterns; if it is constant there are at most two.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- Net revenue rises with the quantity, and the average surplus per unit of additional revenue rises. -/
structure Rising (g : Game) : Prop where
  ρ_mono : StrictMonoOn g.ρ (Icc 0 g.x0)
  slope : ∀ a ∈ Icc 0 g.x0, ∀ b ∈ Icc 0 g.x0, ∀ c ∈ Icc 0 g.x0, ∀ d ∈ Icc 0 g.x0, a < b → c < d → a ≤ c → b ≤ d →
    (g.S b - g.S a) * (g.ρ d - g.ρ c) ≤ (g.S d - g.S c) * (g.ρ b - g.ρ a)

/-- Repayment at a lower and default at a higher weight, both unique: impossible if default can leave as much and repayment as little as the other does. -/
lemma no_swap_up (h : g.Regular) (hf : g.Rising) (hκ : g.D.κ < g.D.φ0) {a b x y z : ℝ} (hab : a < b) (oa : g.Only a true) (ob : g.Only b false)
    (hx : g.Opt a x true) (hy : g.Opt b y false) (top : g.ρ x + (g.D.φ0 - g.D.κ) ≤ g.ρ g.x0) (hz : z ∈ Icc 0 g.x0)
    (bot : g.ρ z + (g.D.φ0 - g.D.κ) ≤ g.ρ y) : False := by
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have hDf : ∀ t, g.D.war false (g.res t) = g.D.y0 + g.ρ t - g.D.φ0 := by intro t; simp [Debtor.war, Debtor.now, res]
  have hDt : ∀ t, g.D.war true (g.res t) = g.D.y0 + g.ρ t - g.D.κ := by intro t; simp [Debtor.war, Debtor.now, res]
  have hw : g.ρ y < g.ρ x + (g.D.φ0 - g.D.κ) := by
    by_contra hc
    refine absurd (harm_strict hab oa hx (by simpa using hy)) (not_lt.2 ?_)
    simp only [Bool.not_true]
    unfold harm
    refine h.G_mono ?_
    rw [hDf, hDt]; linarith [not_lt.1 hc]
  obtain ⟨y', hy', ey⟩ : ∃ y' ∈ Icc y g.x0, g.ρ y' = g.ρ x + (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hy.1.1.2 (h.ρ_cont.mono (Icc_subset_Icc_left hy.1.1.1)) ⟨hw.le, top⟩
  have hzx : z < x := (hf.ρ_mono.lt_iff_lt hz hx.1.1).1 (by linarith)
  obtain ⟨x', hx', ex⟩ : ∃ x' ∈ Icc z x, g.ρ x' = g.ρ y - (g.D.φ0 - g.D.κ) :=
    intermediate_value_Icc hzx.le (h.ρ_cont.mono (Icc_subset_Icc hz.1 hx.1.1.2)) ⟨by linarith, by linarith⟩
  have iY : y' ∈ Icc 0 g.x0 := ⟨hy.1.1.1.trans hy'.1, hy'.2⟩
  have iX : x' ∈ Icc 0 g.x0 := ⟨hz.1.trans hx'.1, hx'.2.trans hx.1.1.2⟩
  have aY : g.Adm y' false := ⟨iY, Debtor.best_up h.debtor hr hy.1.2 (by unfold res; rw [ey]; linarith)⟩
  have aX : g.Adm x' true := ⟨iX, best_down h hκ hx.1.2 (by unfold res; rw [ex]; linarith) (feasible_default h iX)⟩
  have k1 := strictly_better oa hx (y := y') (by simpa using aY)
  have k2 := strictly_better ob hy (y := x') (by simpa using aX)
  have e1 : g.harm y' false = g.harm x true := by unfold harm; rw [hDf, hDt, ey]; congr 1; ring
  have e2 : g.harm x' true = g.harm y false := by unfold harm; rw [hDf, hDt, ex]; congr 1; ring
  simp only [Bool.not_true, Bool.not_false] at k1 k2
  unfold pay at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  have k : g.S y' - g.S y < g.S x - g.S x' := by linarith
  have q1 : x' < x := (hf.ρ_mono.lt_iff_lt iX hx.1.1).1 (by linarith)
  have q2 : y < y' := (hf.ρ_mono.lt_iff_lt hy.1.1 iY).1 (by linarith)
  have q3 : x' < y := (hf.ρ_mono.lt_iff_lt iX hy.1.1).1 (by linarith)
  have q4 : x < y' := (hf.ρ_mono.lt_iff_lt hx.1.1 iY).1 (by linarith)
  have q := hf.slope x' iX x hx.1.1 y hy.1.1 y' iY q1 q2 q3.le q4.le
  rw [ex, ey] at q
  have hδ : 0 < g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y := by linarith
  rw [show g.ρ x - (g.ρ y - (g.D.φ0 - g.D.κ)) = g.ρ x + (g.D.φ0 - g.D.κ) - g.ρ y by ring] at q
  linarith [le_of_mul_le_mul_right q hδ]

/-- **Rising surplus per unit of revenue:** the classification of `finer`, without assuming concave revenue or convex surplus. -/
theorem rising (h : g.Regular) (hf : g.Rising) (hκ : g.D.κ < g.D.φ0) (h0 : ¬ g.D.Best true (g.res g.x0)) :
    ¬ Changes g.Only 3 false ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 true) ∧
      (g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 2 false) ∧
      (g.D.Best false (g.res g.x0 - (g.D.φ0 - g.D.κ)) → g.D.Best true (g.res 0 + (g.D.φ0 - g.D.κ)) → ¬ Changes g.Only 1 true) := by
  have m0 : (0:ℝ) ∈ Icc 0 g.x0 := ⟨le_rfl, h.x0_nonneg⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    have o3 := ho 3 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1 o3
    simp only [Bool.not_false] at o1 o3
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨y, hy⟩ := o2.1
    obtain ⟨z, hz⟩ := o3.1
    exact no_swap_up h hf hκ (hm 1 2 (by omega) (by omega)) o1 o2 hx hy (reversal_top h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le hz.1.1
      (budget_falls h (hm 2 3 (by omega) (by omega)) o2 hy hz).le
  · rintro hA ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    obtain ⟨z, hz⟩ := o2.1
    exact no_swap_up h hf hκ (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA hx.1) hz.1.1
      (budget_falls h (hm 1 2 (by omega) (by omega)) o1 hy hz).le
  · rintro hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    have o2 := ho 2 (by omega)
    rw [ite_eq_left (by decide)] at o0 o2
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_false] at o1
    obtain ⟨x, hx⟩ := o1.1
    obtain ⟨y, hy⟩ := o2.1
    exact no_swap_up h hf hκ (hm 1 2 (by omega) (by omega)) o1 o2 hx hy
      (reversal_top h h0 h00 (hm 0 1 (by omega) (by omega)) o0 hx).le m0 (bot_of h hκ hB hy.1)
  · rintro hA hB ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := ho 1 (by omega)
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide)] at o1
    simp only [Bool.not_true] at o1
    obtain ⟨x, hx⟩ := o0.1
    obtain ⟨y, hy⟩ := o1.1
    exact no_swap_up h hf hκ (hm 0 1 (by omega) (by omega)) o0 o1 hx hy (top_of h hκ hA hx.1) m0 (bot_of h hκ hB hy.1)

end Game

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- **One direction, at most three changes.** Default costs more now, the debtor defaults without sanctions, net revenue rises with the quantity. If the surplus per
unit of revenue rises, the outcome changes at most three times and never as D → R → D → R. If it falls, at most three times and never as R → D → R → D. If it is constant,
at most twice. Damage is any increasing function. -/
theorem one_direction (h : W.Regular pf xf zf) (hκ : W.D.κ < W.D.φ0) (h0 : ¬ W.Free pf xf true) :
    ((game W xf).Rising → ¬ Changes W.Only 4 true ∧ ¬ Changes W.Only 4 false ∧ ¬ Changes W.Only 3 false) ∧
      ((game W xf).Falling → ¬ Changes W.Only 4 true ∧ ¬ Changes W.Only 4 false ∧ ¬ Changes W.Only 3 true) ∧
      ((game W xf).Rising → (game W xf).Falling → ∀ r, ¬ Changes W.Only 3 r) := by
  have reg := game_regular h
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  simp only [changes_iff h]
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf hf' r => ?_⟩
  · have k := (Game.rising reg hf hκ h0').1
    exact ⟨fun c => k (by simpa using c.tail), fun c => k (c.mono (by norm_num)), k⟩
  · have k := (Game.falling reg hf hκ).1
    exact ⟨fun c => k (c.mono (by norm_num)), fun c => k (by simpa using c.tail), k⟩
  · cases r
    · exact (Game.rising reg hf hκ h0').1
    · exact (Game.falling reg hf' hκ).1

end World

end QR01
