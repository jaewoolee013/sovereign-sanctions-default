import QR01Compare

/-!
# Q-R01, extension: any debtor that reacts to the sanction through net oil revenue

The two-date debtor of `QR01Game` is replaced by a general reply: which decision is optimal at net oil
revenue `v`, and what is left for the war. This covers sanctions that persist, borrowing after repayment, and bond
prices that depend on the sanction through revenue. Two properties are used: one decision `u` is optimal exactly
above a threshold `vs`, and for each decision the resources for the war rise with revenue.
-/

open Set

namespace QR01

/-- Behaviour of a debtor as a function of net oil revenue. -/
structure Reply where
  Best : Bool → ℝ → Prop
  war : Bool → ℝ → ℝ

/-- The policy problem with a general reply. The other fields are as in `Game`. -/
structure RGame where
  x0 : ℝ
  ρ : ℝ → ℝ
  S : ℝ → ℝ
  R : Reply
  G : ℝ → ℝ
  L : ℝ

namespace RGame

variable (g : RGame)

def Adm (x : ℝ) (r : Bool) : Prop := x ∈ Icc 0 g.x0 ∧ g.R.Best r (g.ρ x)
def harm (x : ℝ) (r : Bool) : ℝ := g.G (g.R.war r (g.ρ x))
def claim (r : Bool) : ℝ := if r then g.L else 0
def pay (η x : ℝ) (r : Bool) : ℝ := g.S x + g.claim r - η * g.harm x r
def Opt (η x : ℝ) (r : Bool) : Prop := g.Adm x r ∧ ∀ x' r', g.Adm x' r' → g.pay η x' r' ≤ g.pay η x r
def Out (η : ℝ) (r : Bool) : Prop := ∃ x, g.Opt η x r
def Only (η : ℝ) (r : Bool) : Prop := g.Out η r ∧ ¬ g.Out η (!r)

/-- Standing assumptions: the market as before; `u` is the decision taken at high revenue, `vs` the revenue at
which the debtor is indifferent. -/
structure Regular (u : Bool) (vs : ℝ) : Prop where
  x0_nonneg : 0 ≤ g.x0
  ρ_cont : ContinuousOn g.ρ (Icc 0 g.x0)
  S_mono : MonotoneOn g.S (Icc 0 g.x0)
  G_mono : Monotone g.G
  up : ∀ x ∈ Icc 0 g.x0, (g.R.Best u (g.ρ x) ↔ vs ≤ g.ρ x)
  down : ∀ x ∈ Icc 0 g.x0, (g.R.Best (!u) (g.ρ x) ↔ g.ρ x ≤ vs)
  war_mono : ∀ r, Monotone (g.R.war r)

variable {g} {u : Bool} {vs : ℝ}

theorem harm_antitone {η η' x x' : ℝ} {r r' : Bool} (hη : η < η') (h : g.Opt η x r) (h' : g.Opt η' x' r') :
    g.harm x' r' ≤ g.harm x r := by
  have h1 := h.2 _ _ h'.1
  have h2 := h'.2 _ _ h.1
  unfold pay at h1 h2
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hη) (sub_pos.2 (not_le.1 hc))]

/-- A quantity above `x` with net revenue `vs`, if `vs` lies between the values at `x` and at `x0`. -/
lemma reach_vs (h : g.Regular u vs) {x : ℝ} (hx : x ∈ Icc 0 g.x0) (hv : vs ∈ uIcc (g.ρ x) (g.ρ g.x0)) :
    ∃ z ∈ Icc x g.x0, g.ρ z = vs := by
  have hc : ContinuousOn g.ρ (uIcc x g.x0) := by
    rw [uIcc_of_le hx.2]; exact h.ρ_cont.mono (Icc_subset_Icc_left hx.1)
  obtain ⟨z, hz, e⟩ := intermediate_value_uIcc hc hv
  rw [uIcc_of_le hx.2] at hz
  exact ⟨z, hz, e⟩

/-- **Damage ranked the same way as revenue: one change at most.** If at the point of indifference the decision
taken at high revenue also leaves more for the war, the outcome never changes from the other decision to it. -/
theorem aligned (h : g.Regular u vs) (hw : g.R.war (!u) vs ≤ g.R.war u vs) {η₁ η₂ : ℝ} (h12 : η₁ < η₂)
    (o1 : g.Out η₁ (!u)) (o2 : g.Out η₂ u) : g.Out η₁ u := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  have c1 : g.harm x1 (!u) ≤ g.G (g.R.war (!u) vs) := h.G_mono (h.war_mono _ ((h.down x1 a1.1).1 a1.2))
  have c2 : g.G (g.R.war u vs) ≤ g.harm x2 u := h.G_mono (h.war_mono _ ((h.up x2 a2.1).1 a2.2))
  have e : g.harm x2 u = g.harm x1 (!u) := le_antisymm hH (c1.trans ((h.G_mono hw).trans c2))
  refine ⟨x2, a2, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
  have := b2 _ _ a1
  unfold pay at this ⊢
  rw [e] at this ⊢
  linarith

/-- **The decision taken at high revenue is taken without sanctions and brings no loss of claims: one change at most.** -/
theorem no_return (h : g.Regular u vs) (h0 : vs ≤ g.ρ g.x0) (hL : g.claim (!u) ≤ g.claim u) {η₁ η₂ : ℝ} (hη : 0 ≤ η₁)
    (h12 : η₁ < η₂) (o1 : g.Out η₁ (!u)) (o2 : g.Out η₂ u) : g.Out η₁ u := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x2, a2, b2⟩ := o2
  have hH := harm_antitone h12 ⟨a1, b1⟩ ⟨a2, b2⟩
  have h1 := (h.down x1 a1.1).1 a1.2
  obtain ⟨z, hz, ez⟩ := reach_vs h a1.1 (by rw [uIcc_of_le (h1.trans h0)]; exact ⟨h1, h0⟩)
  have hz' : z ∈ Icc 0 g.x0 := ⟨a1.1.1.trans hz.1, hz.2⟩
  have hh : g.harm z u ≤ g.harm x1 (!u) := by
    refine le_trans (h.G_mono (h.war_mono u ?_)) hH
    rw [ez]; exact (h.up x2 a2.1).1 a2.2
  refine ⟨z, ⟨hz', (h.up z hz').2 ez.ge⟩, fun x' r' hx' => (b1 _ _ hx').trans ?_⟩
  have s := h.S_mono a1.1 hz' hz.1
  unfold pay
  nlinarith [mul_le_mul_of_nonneg_left hh hη]

/-- **The decision taken at high revenue is not taken without sanctions: its weights form an interval.** -/
theorem interval (h : g.Regular u vs) (h0 : g.ρ g.x0 < vs) {η₁ η₂ η₃ : ℝ} (hη : 0 ≤ η₁) (h12 : η₁ ≤ η₂) (h23 : η₂ ≤ η₃)
    (o1 : g.Out η₁ u) (o3 : g.Out η₃ u) : g.Out η₂ u := by
  obtain ⟨x1, a1, b1⟩ := o1
  obtain ⟨x3, a3, b3⟩ := o3
  obtain ⟨y, hy, hy0, hy1, hy3⟩ : ∃ y, y ∈ Icc 0 g.x0 ∧ vs ≤ g.ρ y ∧ x1 ≤ y ∧ x3 ≤ y := by
    rcases le_total x1 x3 with e | e
    · exact ⟨x3, a3.1, (h.up _ a3.1).1 a3.2, e, le_rfl⟩
    · exact ⟨x1, a1.1, (h.up _ a1.1).1 a1.2, le_rfl, e⟩
  obtain ⟨z, hz, ez⟩ := reach_vs h hy (by rw [uIcc_of_ge (h0.le.trans hy0)]; exact ⟨h0.le, hy0⟩)
  have hz' : z ∈ Icc 0 g.x0 := ⟨hy.1.trans hz.1, hz.2⟩
  have better : ∀ x, g.Adm x u → x ≤ z → ∀ η, 0 ≤ η → g.pay η x u ≤ g.pay η z u := by
    intro x hx hxz η hη'
    have s := h.S_mono hx.1 hz' hxz
    have w : g.harm z u ≤ g.harm x u := h.G_mono (h.war_mono u (by rw [ez]; exact (h.up x hx.1).1 hx.2))
    unfold pay
    nlinarith [mul_le_mul_of_nonneg_left w hη']
  refine ⟨z, ⟨hz', (h.up z hz').2 ez.ge⟩, fun x' r' hx' => ?_⟩
  have c1 := (b1 _ _ hx').trans (better x1 a1 (hy1.trans hz.1) η₁ hη)
  have c3 := (b3 _ _ hx').trans (better x3 a3 (hy3.trans hz.1) η₃ (hη.trans (h12.trans h23)))
  unfold pay at c1 c3 ⊢
  rcases le_total (g.harm z u) (g.harm x' r') with hh | hh
  · nlinarith [mul_le_mul_of_nonneg_right h12 (sub_nonneg.2 hh)]
  · nlinarith [mul_le_mul_of_nonneg_right h23 (sub_nonneg.2 hh)]

lemma count_one (H : ∀ η₁ η₂, 0 ≤ η₁ → η₁ < η₂ → g.Out η₁ (!u) → g.Out η₂ u → g.Out η₁ u) :
    ¬ Changes g.Only 1 (!u) ∧ ¬ Changes g.Only 2 u := by
  have H1 : ¬ Changes g.Only 1 (!u) := by
    rintro ⟨η, hm, h00, ho⟩
    have o0 := ho 0 (by omega)
    have o1 := (ho 1 (by omega)).1
    rw [ite_eq_left (by decide)] at o0
    rw [ite_eq_right (by decide), Bool.not_not] at o1
    have := o0.2
    rw [Bool.not_not] at this
    exact this (H _ _ h00 (hm 0 1 (by omega) (by omega)) o0.1 o1)
  exact ⟨H1, fun h2 => H1 h2.tail⟩

/-- **How often the outcome can change, for a general reply.** `u` is the decision taken at high revenue.
1. `u` is not taken without sanctions: at most two changes, only as other, `u`, other.
2. `u` is repayment and is taken without sanctions: at most one change, from repayment to default.
3. At the point of indifference `u` leaves at least as much for the war: at most one change, from `u` to the other decision. -/
theorem reply_bounds (h : g.Regular u vs) (hL : 0 ≤ g.L) :
    (g.ρ g.x0 < vs → ¬ Changes g.Only 2 u ∧ ¬ Changes g.Only 3 (!u)) ∧
    (u = true → vs ≤ g.ρ g.x0 → ¬ Changes g.Only 1 false ∧ ¬ Changes g.Only 2 true) ∧
    (g.R.war (!u) vs ≤ g.R.war u vs → ¬ Changes g.Only 1 (!u) ∧ ¬ Changes g.Only 2 u) := by
  refine ⟨fun h0 => ?_, fun hu h0 => ?_, fun hw => count_one fun _ _ _ h12 o1 o2 => aligned h hw h12 o1 o2⟩
  · have H : ¬ Changes g.Only 2 u := by
      rintro ⟨η, hm, h00, ho⟩
      have o0 := (ho 0 (by omega)).1
      have o1 := (ho 1 (by omega)).2
      have o2 := (ho 2 (by omega)).1
      rw [ite_eq_left (by decide)] at o0 o2
      rw [ite_eq_right (by decide), Bool.not_not] at o1
      exact o1 (interval h h0 h00 (hm 0 1 (by omega) (by omega)).le (hm 1 2 (by omega) (by omega)).le o0 o2)
    refine ⟨H, fun h3 => H ?_⟩
    have := h3.tail
    rwa [Bool.not_not] at this
  · subst hu
    exact count_one (u := true) fun _ _ h1 h12 o1 o2 => no_return h h0 (by simpa [claim] using hL) h1 h12 o1 o2

end RGame

/-- The two-date debtor is a special case. -/
def Game.toReply (g : Game) : RGame where
  x0 := g.x0
  ρ := g.ρ
  S := g.S
  R := ⟨fun r v => g.D.Best r (g.D.y0 + v), fun r v => g.D.war r (g.D.y0 + v)⟩
  G := g.G
  L := g.L

lemma Game.toReply_only (g : Game) (η : ℝ) (r : Bool) : g.toReply.Only η r ↔ g.Only η r := Iff.rfl

/-! ### Borrowing after repayment, with bond prices that depend on the sanction -/

/-- A debtor that can issue new debt after repaying. Sanctions persist, so oil revenue `v` accrues at both dates. At
date 1 it can default on the new debt and then loses the share `l` of its income. Lenders are competitive and
value a sure unit at date 1 at `Q`. Utility is linear, so revenue would cancel without borrowing. -/
structure Roller where
  y0 : ℝ
  y1 : ℝ
  κ : ℝ
  φ0 : ℝ
  φ1 : ℝ
  β : ℝ
  Q : ℝ
  l : ℝ

namespace Roller

variable (d : Roller)

/-- Value at date 1 with new debt `b`: pay, or default and lose the share `l` of income. -/
noncomputable def later (v b : ℝ) : ℝ := max (d.y1 + v - b) ((1 - d.l) * (d.y1 + v))

open Classical in
/-- Bond price: `Q` if the debtor is willing to pay `b` at date 1, zero otherwise. It depends on the sanction
through `v`. -/
noncomputable def bond (v b : ℝ) : ℝ := if (1 - d.l) * (d.y1 + v) ≤ d.y1 + v - b then d.Q else 0

/-- Value of repaying the old debt and issuing `b`. -/
noncomputable def plan (v b : ℝ) : ℝ := d.y0 + v - d.κ + d.bond v b * b + d.β * d.later v b

/-- Value of default on the old debt, without access to new debt. -/
noncomputable def deflt (v : ℝ) : ℝ := d.y0 + v - d.φ0 + d.β * (d.y1 + v - d.φ1)

/-- An optimal issue after repayment. -/
def Issue (v b : ℝ) : Prop := 0 ≤ b ∧ ∀ b', 0 ≤ b' → d.plan v b' ≤ d.plan v b

/-- Optimal decisions on the old debt, and resources left for the war. -/
noncomputable def reply : Reply where
  Best := fun r v => if r then ∃ b, d.Issue v b ∧ d.deflt v ≤ d.plan v b else ∃ b, d.Issue v b ∧ d.plan v b ≤ d.deflt v
  war := fun r v => if r then d.y0 + v - d.κ + d.Q * (d.l * (d.y1 + v)) else d.y0 + v - d.φ0

/-- Revenue at which the debtor is indifferent. -/
noncomputable def vs : ℝ := (d.κ - d.φ0 - d.β * d.φ1) / ((d.Q - d.β) * d.l) - d.y1

structure Ok : Prop where
  β0 : 0 < d.β
  Q0 : d.β < d.Q
  l0 : 0 < d.l
  y1 : 0 < d.y1

variable {d}

lemma plan_limit {v : ℝ} :
    d.plan v (d.l * (d.y1 + v)) = d.y0 + v - d.κ + d.Q * (d.l * (d.y1 + v)) + d.β * ((1 - d.l) * (d.y1 + v)) := by
  have e : d.y1 + v - d.l * (d.y1 + v) = (1 - d.l) * (d.y1 + v) := by ring
  unfold plan bond later
  rw [e, ite_eq_left le_rfl, max_self]

/-- The debtor issues exactly as much as it can commit to repay. -/
lemma issue_iff (h : d.Ok) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) : d.Issue v b ↔ b = d.l * (d.y1 + v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hi : 0 < d.y1 + v := by linarith
  have hB : 0 < d.l * (d.y1 + v) := mul_pos h3 hi
  have up : ∀ b, 0 ≤ b → b ≠ d.l * (d.y1 + v) → d.plan v b < d.plan v (d.l * (d.y1 + v)) := by
    intro b hb hne
    rw [plan_limit]
    unfold plan bond later
    by_cases hc : (1 - d.l) * (d.y1 + v) ≤ d.y1 + v - b
    · rw [ite_eq_left hc, max_eq_left hc]
      have hlt : b < d.l * (d.y1 + v) := lt_of_le_of_ne (by linarith) hne
      nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hlt)]
    · rw [ite_eq_right hc, max_eq_right (not_le.1 hc).le]
      nlinarith [mul_pos (h1.trans h2) hB]
  constructor
  · rintro ⟨hb, H⟩
    by_contra hne
    exact absurd (H _ hB.le) (not_le.2 (up b hb hne))
  · rintro rfl
    refine ⟨hB.le, fun b' hb' => ?_⟩
    by_cases e : b' = d.l * (d.y1 + v)
    · rw [e]
    · exact (up b' hb' e).le

/-- **The rich debtor repays.** Repayment is optimal exactly when revenue is at least `vs`. -/
lemma reply_iff (h : d.Ok) {v : ℝ} (hv : 0 ≤ v) (r : Bool) :
    d.reply.Best r v ↔ if r then d.vs ≤ v else v ≤ d.vs := by
  have hp : 0 < (d.Q - d.β) * d.l := mul_pos (sub_pos.2 h.Q0) h.l0
  have key : d.plan v (d.l * (d.y1 + v)) - d.deflt v = (v - d.vs) * ((d.Q - d.β) * d.l) := by
    rw [plan_limit]
    unfold deflt vs
    have : (d.κ - d.φ0 - d.β * d.φ1) / ((d.Q - d.β) * d.l) * ((d.Q - d.β) * d.l) = d.κ - d.φ0 - d.β * d.φ1 :=
      div_mul_cancel₀ _ hp.ne'
    linear_combination this
  unfold reply
  cases r
  · simp only [Bool.false_eq_true, ite_false, issue_iff h hv, exists_eq_left]
    constructor <;> intro H
    · by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hp]
    · nlinarith [mul_nonneg (sub_nonneg.2 H) hp.le]
  · simp only [ite_true, issue_iff h hv, exists_eq_left]
    constructor <;> intro H
    · by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hp]
    · nlinarith [mul_nonneg (sub_nonneg.2 H) hp.le]

/-- At the point of indifference repayment leaves more for the war exactly when the new debt is at least the later cost
of default. -/
lemma war_at_vs (h : d.Ok) : d.reply.war false d.vs ≤ d.reply.war true d.vs ↔ d.φ1 ≤ d.l * (d.y1 + d.vs) := by
  have hp : 0 < (d.Q - d.β) * d.l := mul_pos (sub_pos.2 h.Q0) h.l0
  have e : (d.y1 + d.vs) * ((d.Q - d.β) * d.l) = d.κ - d.φ0 - d.β * d.φ1 := by
    unfold vs
    rw [add_sub_cancel]
    exact div_mul_cancel₀ _ hp.ne'
  unfold reply
  simp only [Bool.false_eq_true, ite_false, ite_true]
  constructor <;> intro H
  · nlinarith [h.β0]
  · nlinarith [mul_nonneg h.β0.le (sub_nonneg.2 H)]

end Roller

namespace World

/-- The oil market of `W` with another debtor. `T` is the discounted number of dates at which the sanction, and with it the
loss of oil surplus, is in force: `T = 1 + βh` if it lasts for both dates. -/
noncomputable def withReply (W : World) (xf : ℝ) (R : Reply) (T L : ℝ) : RGame where
  x0 := xf
  ρ := (game W xf).ρ
  S := fun x => T * (game W xf).S x
  R := R
  G := W.G
  L := L

variable {W : World} {pf xf zf : ℝ}

lemma roller_regular (h : W.Regular pf xf zf) {d : Roller} (hd : d.Ok) {T : ℝ} (hT : 0 ≤ T) (L : ℝ) :
    (W.withReply xf d.reply T L).Regular true d.vs where
  x0_nonneg := h.free.quantity.1
  ρ_cont := (game_regular h).ρ_cont
  S_mono := fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left ((game_regular h).S_mono hx hy hxy) hT
  G_mono := h.damage
  up := fun x hx => (Roller.reply_iff hd ((game_regular h).ρ_nonneg x hx) true).trans (by simp only [ite_true]; exact Iff.rfl)
  down := fun x hx => (Roller.reply_iff hd ((game_regular h).ρ_nonneg x hx) false).trans (by
    simp only [Bool.false_eq_true, ite_false]; exact Iff.rfl)
  war_mono := by
    have hQ : 0 < d.Q := hd.β0.trans hd.Q0
    intro r a b hab
    show d.reply.war r a ≤ d.reply.war r b
    unfold Roller.reply
    cases r
    · simp only [Bool.false_eq_true, ite_false]; linarith
    · simp only [ite_true]
      nlinarith [mul_nonneg (mul_pos hQ hd.l0).le (sub_nonneg.2 hab)]

/-- **Sanction-dependent borrowing.** For every oil market and every such debtor: at most one change, from repayment to
default, if the debtor repays without sanctions, or if the new debt at the point of indifference is at least the later
cost of default. In the remaining case at most two changes, only as default, repayment, default. -/
theorem roller_bounds (h : W.Regular pf xf zf) {d : Roller} (hd : d.Ok) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ((d.vs ≤ pf * xf - W.C xf ∨ d.φ1 ≤ d.l * (d.y1 + d.vs)) →
      ¬ Changes (W.withReply xf d.reply T L).Only 1 false ∧ ¬ Changes (W.withReply xf d.reply T L).Only 2 true) ∧
    (pf * xf - W.C xf < d.vs →
      ¬ Changes (W.withReply xf d.reply T L).Only 2 true ∧ ¬ Changes (W.withReply xf d.reply T L).Only 3 false) := by
  obtain ⟨b1, b2, b3⟩ := RGame.reply_bounds (roller_regular h hd hT L) hL
  have e : (W.withReply xf d.reply T L).ρ (W.withReply xf d.reply T L).x0 = pf * xf - W.C xf := by
    show W.price xf * xf - W.C xf = _
    rw [price_free h]
  rw [e] at b1 b2
  refine ⟨fun H => ?_, b1⟩
  rcases H with H | H
  · exact b2 rfl H
  · exact b3 ((Roller.war_at_vs hd).2 H)

end World

end QR01
