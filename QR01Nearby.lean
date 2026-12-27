import QR01Limit
import Mathlib.Topology.Compactness.Compact

/-!
# Q-R01, small changes of the debtor and of the claims

In the economy with infinitely many changes the debtor is exactly indifferent at oil revenue `φ0 - κ`. Does the result rest on that coincidence? For infinitely many
changes at arbitrarily large weights it must (`World.ends_of_the_scale`). For any given finite number of changes it does not: a unique outcome survives small changes of all numbers that describe the
debtor and the claims, as long as the debtor is not indifferent under some optimal sanction.
-/

open Set Filter Topology

namespace QR01

namespace Game

/-- **Stability.** A continuous family of games with common quantities. If the outcome is unique at the weight `η` and the debtor is not indifferent under one optimal
sanction, the outcome is the same and unique for all nearby members of the family. -/
theorem only_nearby {Θ : Type*} [TopologicalSpace Θ] {g : Θ → Game} {t : Θ} {X η x : ℝ} {r : Bool} (hX : ∀ s, (g s).x0 = X)
    (hreg : ∀ᶠ s in 𝓝 t, (g s).Regular ∧ ((g s).Out η true ∨ (g s).Out η false))
    (hpay : ∀ r, ∀ y ∈ Icc 0 X, Tendsto (fun z : Θ × ℝ => (g z.1).pay η z.2 r) (𝓝[univ ×ˢ Icc 0 X] (t, y)) (𝓝 ((g t).pay η y r)))
    (hadm : ∀ r, ∀ y ∈ Icc 0 X, ¬ (g t).Adm y r → ∀ᶠ z : Θ × ℝ in 𝓝[univ ×ˢ Icc 0 X] (t, y), ¬ (g z.1).Adm z.2 r)
    (ho : (g t).Only η r) (hx : (g t).Opt η x r) (hn : ¬ (g t).Adm x (!r)) : ∀ᶠ s in 𝓝 t, (g s).Only η r := by
  have ix : x ∈ Icc 0 X := by have := hx.1.1; rwa [hX] at this
  have line : Tendsto (fun s => (s, x)) (𝓝 t) (𝓝[univ ×ˢ Icc 0 X] (t, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left x).tendsto t, Eventually.of_forall fun s => ⟨mem_univ _, ix⟩⟩
  have e1 : ∀ᶠ s in 𝓝 t, ¬ (g s).Adm x (!r) := line.eventually (hadm (!r) x ix hn)
  have p1 : Tendsto (fun s => (g s).pay η x r) (𝓝 t) (𝓝 ((g t).pay η x r)) := (hpay r x ix).comp line
  have tube : ∀ y ∈ Icc 0 X, ∀ᶠ z : Θ × ℝ in 𝓝 (t, y), z.2 ∈ Icc 0 X → (g z.1).Adm z.2 (!r) → (g z.1).pay η z.2 (!r) < (g z.1).pay η x r := by
    intro y hy
    have main : ∀ᶠ z : Θ × ℝ in 𝓝[univ ×ˢ Icc 0 X] (t, y), (g z.1).Adm z.2 (!r) → (g z.1).pay η z.2 (!r) < (g z.1).pay η x r := by
      by_cases ha : (g t).Adm y (!r)
      · have k := strictly_better ho hx ha
        have b : Tendsto (fun z : Θ × ℝ => (g z.1).pay η x r) (𝓝[univ ×ˢ Icc 0 X] (t, y)) (𝓝 ((g t).pay η x r)) :=
          p1.comp ((continuous_fst.tendsto (t, y)).mono_left nhdsWithin_le_nhds)
        exact ((hpay (!r) y hy).eventually_lt b k).mono fun _ h _ => h
      · exact (hadm _ y hy ha).mono fun _ h h' => absurd h' h
    exact (eventually_nhdsWithin_iff.1 main).mono fun z h hz => h ⟨mem_univ _, hz⟩
  have all := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun s y => y ∈ Icc 0 X → (g s).Adm y (!r) → (g s).pay η y (!r) < (g s).pay η x r) tube
  filter_upwards [hreg, e1, all] with s ⟨h1, h2⟩ h3 h4
  have ax : (g s).Adm x r := by
    have := adm_nonempty h1 x (by rw [hX]; exact ix)
    cases r
    · exact this.resolve_left h3
    · exact this.resolve_right h3
  have no : ¬ (g s).Out η (!r) := by
    rintro ⟨y, hy, hb⟩
    have iy : y ∈ Icc 0 X := by have := hy.1; rwa [hX] at this
    exact absurd (h4 y iy iy hy) (not_lt.2 (hb _ _ ax))
  refine ⟨?_, no⟩
  cases r
  · exact h2.resolve_left no
  · exact h2.resolve_right no

end Game

/-- The numbers `(y0, y1, κ, B, φ0, φ1, β, α, βh)` of an economy. -/
abbrev Numbers := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

namespace World

variable (W : World)

def numbers : Numbers := (W.D.y0, W.D.y1, W.D.κ, W.D.B, W.D.φ0, W.D.φ1, W.D.β, W.α, W.βh)

/-- The same oil market, utility and damage with other numbers. -/
def tune (n : Numbers) : World where
  B := W.B
  E := W.E
  C := W.C
  cap := W.cap
  D := { y0 := n.1, y1 := n.2.1, κ := n.2.2.1, B := n.2.2.2.1, φ0 := n.2.2.2.2.1, φ1 := n.2.2.2.2.2.1, β := n.2.2.2.2.2.2.1, fl := W.D.fl, U := W.D.U, V := W.D.V }
  G := W.G
  α := n.2.2.2.2.2.2.2.1
  βh := n.2.2.2.2.2.2.2.2

lemma tune_numbers : W.tune W.numbers = W := rfl

/-- Both decisions leave more than the minimum even without oil, and later utility is continuous at the two later incomes. -/
structure Slack : Prop where
  repay : W.D.fl < W.D.y0 - W.D.κ
  default : W.D.fl < W.D.y0 - W.D.φ0
  V_repay : ContinuousAt W.D.V (W.D.y1 - W.D.B)
  V_default : ContinuousAt W.D.V (W.D.y1 - W.D.φ1)

variable {W} {pf xf zf : ℝ}

lemma near_lt {f : Numbers → ℝ} (hf : Continuous f) {n : Numbers} {c : ℝ} (h : c < f n) : ∀ᶠ m in 𝓝 n, c < f m :=
  hf.continuousAt.eventually (lt_mem_nhds h)

lemma tune_regular (h : W.Regular pf xf zf) (hs : W.Strict) (hl : W.Slack) :
    ∀ᶠ n in 𝓝 W.numbers, (W.tune n).Regular pf xf zf ∧ (W.tune n).Strict := by
  have hα : 0 < W.α ∧ 0 < W.D.κ + W.βh * W.D.B := by
    have := hs.claims_pos
    unfold claims at this
    rcases h.α_nonneg.eq_or_lt with e | e
    · rw [← e, zero_mul] at this; exact absurd this (lt_irrefl _)
    · exact ⟨e, by by_contra hc; nlinarith [not_lt.1 hc]⟩
  have c1 : ∀ᶠ n : Numbers in 𝓝 W.numbers, 0 < n.2.2.2.2.2.2.1 :=
    near_lt (f := fun n : Numbers => n.2.2.2.2.2.2.1) (by fun_prop) h.debtor.β_pos
  have c2 : ∀ᶠ n : Numbers in 𝓝 W.numbers, 0 < n.2.2.2.2.2.2.2.1 :=
    near_lt (f := fun n : Numbers => n.2.2.2.2.2.2.2.1) (by fun_prop) hα.1
  have c3 : ∀ᶠ n : Numbers in 𝓝 W.numbers, 0 < n.2.2.1 + n.2.2.2.2.2.2.2.2 * n.2.2.2.1 :=
    near_lt (f := fun n : Numbers => n.2.2.1 + n.2.2.2.2.2.2.2.2 * n.2.2.2.1) (by fun_prop) hα.2
  have c4 : ∀ᶠ n : Numbers in 𝓝 W.numbers, W.D.fl < n.1 - n.2.2.2.2.1 :=
    near_lt (f := fun n : Numbers => n.1 - n.2.2.2.2.1) (by fun_prop) hl.default
  filter_upwards [c1, c2, c3, c4] with n h1 h2 h3 h4
  exact ⟨⟨⟨h1, h.debtor.concave, h.debtor.mono, h.debtor.cont, h.debtor.mono1, h4.le⟩, h.cost_convex, h.cost_cont, h.cost_zero, h.others,
    ⟨h.free.price, h.free.quantity, h.free.supply, h.free.buys, h.free.clear⟩, h.free_unique, h.purchase, h.absorb, h.damage, h2.le, h3.le⟩,
    ⟨hs.G_strict, hs.G_cont, mul_pos h2 h3⟩⟩

/-- The debtor's value of a decision changes continuously with the numbers and with revenue. -/
lemma value_tendsto (h : W.Regular pf xf zf) (hl : W.Slack) (r : Bool) {y : ℝ} (hy : y ∈ Icc 0 xf) :
    Tendsto (fun z : Numbers × ℝ => (W.tune z.1).D.value r ((game (W.tune z.1) xf).res z.2)) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y))
      (𝓝 (W.D.value r ((game W xf).res y))) ∧
    ∀ᶠ z : Numbers × ℝ in 𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y), (W.tune z.1).D.Feasible r ((game (W.tune z.1) xf).res z.2) := by
  have reg := game_regular h
  have hρ : Tendsto (fun z : Numbers × ℝ => (game W xf).ρ z.2) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y)) (𝓝 ((game W xf).ρ y)) := by
    refine (reg.ρ_cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
    exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun z hz => hz.2)
  have nn := reg.ρ_nonneg y hy
  have num : ∀ {f : Numbers → ℝ}, Continuous f → Tendsto (fun z : Numbers × ℝ => f z.1) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y)) (𝓝 (f W.numbers)) :=
    fun {f} hf => ((hf.comp continuous_fst).tendsto (W.numbers, y)).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun z : Numbers × ℝ => (W.tune z.1).D.war r ((game (W.tune z.1) xf).res z.2)) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y))
      (𝓝 (W.D.war r ((game W xf).res y))) := by
    cases r
    · have a := (num (f := fun n => n.1) (by fun_prop)).add hρ |>.sub (num (f := fun n => n.2.2.2.2.1) (by fun_prop))
      exact a
    · have a := (num (f := fun n => n.1) (by fun_prop)).add hρ |>.sub (num (f := fun n => n.2.2.1) (by fun_prop))
      exact a
  have hin : W.D.fl < W.D.war r ((game W xf).res y) := by
    have h1 := hl.repay; have h2 := hl.default
    have e : (game W xf).res y = W.D.y0 + (game W xf).ρ y := rfl
    rw [e]
    cases r <;> simp only [Debtor.war, Debtor.now, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  refine ⟨?_, (hw.eventually (lt_mem_nhds hin)).mono fun z hz => le_of_lt hz⟩
  have hU : ContinuousAt W.D.U (W.D.war r ((game W xf).res y)) := h.debtor.cont.continuousAt (Ici_mem_nhds hin)
  have hβ := num (f := fun n => n.2.2.2.2.2.2.1) (by fun_prop)
  cases r
  · have hV := hl.V_default.tendsto.comp (num (f := fun n => n.2.1 - n.2.2.2.2.2.1) (by fun_prop))
    exact (hU.tendsto.comp hw).add (hβ.mul hV)
  · have hV := hl.V_repay.tendsto.comp (num (f := fun n => n.2.1 - n.2.2.2.1) (by fun_prop))
    exact (hU.tendsto.comp hw).add (hβ.mul hV)

/-- **A unique outcome survives small changes of the debtor and the claims** if the debtor is not indifferent under some optimal sanction. -/
theorem only_nearby (h : W.Regular pf xf zf) (hs : W.Strict) (hl : W.Slack) {η q p x z : ℝ} {r : Bool} (hη : 0 ≤ η) (ho : W.Only η r)
    (hx : W.Opt η q p x z r) (hn : ¬ W.D.Best (!r) (W.D.y0 + (p * x - W.C x))) : ∀ᶠ n in 𝓝 W.numbers, (W.tune n).Only η r := by
  have reg := game_regular h
  have key := tune_regular h hs hl
  have hx' : (game W xf).Opt η x r := by
    obtain ⟨a, b⟩ := play_reduce h hx.1
    refine ⟨a, fun x' r' ha => ?_⟩
    have p' := play_of_adm h ha
    rw [← b η, ← (play_reduce h p').2 η]
    exact hx.2 _ _ _ _ _ p'
  have hn' : ¬ (game W xf).Adm x (!r) := by
    intro ha
    have ep := price_unique h ha.1 hx.1.market.price hx.1.market.buys hx.1.market.clear
    rw [ep] at hn
    exact hn ha.2
  have H := Game.only_nearby (g := fun n => game (W.tune n) xf) (t := W.numbers) (X := xf) (η := η) (x := x) (r := r) (fun _ => rfl)
    (key.mono fun n hN => ⟨game_regular hN.1, Game.exists_opt (game_regular hN.1) (surplus_cont hN.1) hN.2.G_cont hη⟩) ?_ ?_
    ((only_iff h η r).1 ho) hx' hn'
  · filter_upwards [H, key] with n h1 h2
    exact (only_iff h2.1 η r).2 h1
  · -- welfare
    intro s y hy
    have hρ : Tendsto (fun z : Numbers × ℝ => (game W xf).ρ z.2) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y)) (𝓝 ((game W xf).ρ y)) := by
      refine (reg.ρ_cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
      exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun z hz => hz.2)
    have hS : Tendsto (fun z : Numbers × ℝ => (game W xf).S z.2) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y)) (𝓝 ((game W xf).S y)) := by
      refine (surplus_cont h y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
      exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun z hz => hz.2)
    have num : ∀ {f : Numbers → ℝ}, Continuous f → Tendsto (fun z : Numbers × ℝ => f z.1) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, y)) (𝓝 (f W.numbers)) :=
      fun {f} hf => ((hf.comp continuous_fst).tendsto (W.numbers, y)).mono_left nhdsWithin_le_nhds
    cases s
    · have a := (num (f := fun n => n.1) (by fun_prop)).add hρ |>.sub (num (f := fun n => n.2.2.2.2.1) (by fun_prop))
      exact (hS.add tendsto_const_nhds).sub (((hs.G_cont.tendsto _).comp a).const_mul η)
    · have a := (num (f := fun n => n.1) (by fun_prop)).add hρ |>.sub (num (f := fun n => n.2.2.1) (by fun_prop))
      have c := num (f := fun n : Numbers => n.2.2.2.2.2.2.2.1 * (n.2.2.1 + n.2.2.2.2.2.2.2.2 * n.2.2.2.1)) (by fun_prop)
      exact (hS.add c).sub (((hs.G_cont.tendsto _).comp a).const_mul η)
  · -- replies
    intro s y hy hna
    have f0 := (value_tendsto h hl s hy).2
    have fb : ∀ r', W.D.Feasible r' ((game W xf).res y) := fun r' => (value_tendsto h hl r' hy).2.self_of_nhdsWithin ⟨mem_univ _, hy⟩
    have hlt : W.D.value s ((game W xf).res y) < W.D.value (!s) ((game W xf).res y) := by
      by_contra hc
      exact hna ⟨hy, fb s, fun _ => not_lt.1 hc⟩
    filter_upwards [(value_tendsto h hl s hy).1.eventually_lt (value_tendsto h hl (!s) hy).1 hlt, (value_tendsto h hl (!s) hy).2] with z h1 h2 h3
    exact absurd (h3.2.2 h2) (not_le.2 h1)

end World

end QR01
