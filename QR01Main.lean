import QR01Primitive
import QR01Robust
import QR01Controls
import QR01Patterns
import QR01Endless
import Mathlib.Tactic.IntervalCases

/-!
# Q-R01, the answer

* `free_repay_exact`, `classification`: exact conditions, for every economy;
* `no_reversal_primitive`, `unbounded`: the sharp revenue condition in the remaining case;
* `answer`: how often the outcome can change, by the two properties of the debtor, with every bound attained;
* `answer_well_behaved`: the same when total demand is concave in the price.
-/

open Set

namespace QR01

namespace World

variable {W : World} {pf xf zf : ℝ}

/-- **The payment due exceeds the date 0 cost of default and the debtor repays without sanctions.** The outcome
changes, from repayment to default and exactly once, if and only if a debtor with oil revenue `κ - φ0` would
default. Otherwise repayment is the only outcome at all weights. -/
theorem free_repay_exact (h : W.Regular pf xf zf) (hs : W.Strict) (hκ : W.D.φ0 < W.D.κ) (h0 : W.Free pf xf true) :
    (W.D.Best true (W.D.y0 + (W.D.κ - W.D.φ0)) ↔ ∀ η, 0 ≤ η → W.Only η true) ∧
    (¬ W.D.Best true (W.D.y0 + (W.D.κ - W.D.φ0)) ↔
      ∃ ηs > 0, (∀ η, 0 ≤ η → η < ηs → W.Only η true) ∧ (∀ η, ηs < η → W.Only η false) ∧
        W.Out ηs true ∧ W.Out ηs false) := by
  have hg := Game.free_repay (game_sharp h hs) hκ ((free_iff h true).2 h0)
  simp only [only_iff h, out_iff h]
  have no : (∀ η, 0 ≤ η → (game W xf).Only η true) →
      (∃ ηs > 0, (∀ η, 0 ≤ η → η < ηs → (game W xf).Only η true) ∧ (∀ η, ηs < η → (game W xf).Only η false) ∧
        (game W xf).Out ηs true ∧ (game W xf).Out ηs false) → False := by
    rintro a ⟨ηs, hp, -, -, -, b⟩
    exact (a ηs (le_of_lt hp)).2 b
  constructor
  · refine ⟨hg.1, fun a => ?_⟩
    by_contra hE
    exact no a (hg.2 hE)
  · exact ⟨hg.2, fun a hE => no (hg.1 hE) a⟩

/-- **The debtor does not take the costly decision `r` without sanctions** (`r` is repayment if `φ0 < κ` and default
if `κ < φ0`). Exactly one of the following holds: no limit induces `r`; or there is a pivot `xh`, the largest quantity
that induces `r`, and the set of weights at which `r` is an optimal outcome is
* empty or an upper interval `[a, ∞)`, if the debtor passes the embargo test;
* a bounded interval `[a, b]` if it fails and the chord condition holds; empty if it fails and the chord condition fails.
Where the set is empty, the other decision is the only outcome. -/
theorem classification (h : W.Regular pf xf zf) (hs : W.Strict) {r : Bool} (hr : W.D.now (!r) < W.D.now r)
    (h0 : ¬ W.Free pf xf r) :
    ((∀ x, ¬ (game W xf).Adm x r) ∧ ∀ η, 0 ≤ η → W.Only η (!r)) ∨
    ∃ xh, (game W xf).Pivot r xh ∧
      ((game W xf).Test r → (∀ η, 0 ≤ η → W.Only η (!r)) ∨ ∃ a, 0 ≤ a ∧ ∀ η, 0 ≤ η → (W.Out η r ↔ a ≤ η)) ∧
      ((game W xf).res xh < W.D.y0 + (W.D.now r - W.D.now (!r)) →
        ∃ a, 0 ≤ a ∧ (∀ η, 0 ≤ η → (W.Out η r ↔ a ≤ η)) ∧ ∃ N, ∀ η, N < η → W.Only η r) ∧
      (¬ (game W xf).Test r → (game W xf).Chord r xh → ∃ a b, 0 ≤ a ∧ a ≤ b ∧ ∀ η, 0 ≤ η → (W.Out η r ↔ a ≤ η ∧ η ≤ b)) ∧
      (¬ (game W xf).Test r → ¬ (game W xf).Chord r xh → ∀ η, 0 ≤ η → W.Only η (!r)) ∧
      (W.Out 0 r ↔ (game W xf).S xf + (game W xf).claim (!r) ≤ (game W xf).S xh + (game W xf).claim r) := by
  have sh := game_sharp h hs
  have h0' : ¬ (game W xf).D.Best r ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h r).1 a)
  have hr' : (game W xf).D.now (!r) < (game W xf).D.now r := hr
  simp only [only_iff h, out_iff h]
  by_cases he : ∃ x, (game W xf).Adm x r
  · right
    obtain ⟨xh, hp⟩ := Game.exists_pivot sh.reg hr' h0' he
    obtain ⟨c1, c2, c3⟩ := Game.free_other sh hr' h0' hp
    refine ⟨xh, hp, Game.pass_upper sh hr' h0', fun hc => ?_, fun hE hch => ?_, c3, Game.start_iff sh h0' hp⟩
    · obtain ⟨a, ha, b, -, c⟩ := c1 hc
      exact ⟨a, ha, b, c⟩
    · obtain ⟨a, b, ha, hab, c, -⟩ := c2 hE hch
      exact ⟨a, b, ha, hab, c⟩
  · left
    have he' : ∀ x, ¬ (game W xf).Adm x r := fun x hx => he ⟨x, hx⟩
    exact ⟨he', fun η hη => Game.never sh he' hη⟩

/-- Plays when an indifferent debtor repays. -/
def PlayT (W : World) (q p x z : ℝ) (r : Bool) : Prop :=
  W.Play q p x z r ∧ (r = false → ¬ W.D.Best true (W.D.y0 + (p * x - W.C x)))

/-- Optimal sanctions when an indifferent debtor repays. -/
def OptT (W : World) (η q p x z : ℝ) (r : Bool) : Prop :=
  W.PlayT q p x z r ∧ ∀ q' p' x' z' r', W.PlayT q' p' x' z' r' → W.welfare η p' x' z' r' ≤ W.welfare η p x z r

/-- An optimal sanction under this rule is an optimal sanction of the reduced game under this rule. -/
lemma optT_reduce (h : W.Regular pf xf zf) {η q p x z : ℝ} {r : Bool} (ho : W.OptT η q p x z r) :
    (game W xf).OptT η x r := by
  have conv : ∀ {q p x z r}, W.PlayT q p x z r → (game W xf).AdmT x r := by
    intro q p x z r hp
    obtain ⟨a, b⟩ := play_reduce h hp.1
    have hx : x ∈ Icc 0 xf := a.1
    have ep := price_unique h hx hp.1.market.price hp.1.market.buys hp.1.market.clear
    refine ⟨a.1, ?_⟩
    cases r
    · have := hp.2 rfl
      rw [ep] at this
      simp only [Bool.false_eq_true, ite_false]
      exact this
    · simp only [ite_true]; exact a.2
  refine ⟨conv ho.1, fun x' r' hx' => ?_⟩
  have hp := play_of_adm h (Game.admT_adm (game_regular h) hx')
  have hT : W.PlayT x' (W.price x') x' (W.bought x') r' := by
    refine ⟨hp, fun e => ?_⟩
    subst e
    have := hx'.2
    simp only [Bool.false_eq_true, ite_false] at this
    exact this
  rw [← (play_reduce h hp).2 η, ← (play_reduce h ho.1.1).2 η]
  exact ho.2 _ _ _ _ _ hT

/-- As `Only`, when an indifferent debtor repays. -/
def OnlyT (W : World) (η : ℝ) (r : Bool) : Prop :=
  (∃ q p x z, W.OptT η q p x z r) ∧ ¬ ∃ q p x z, W.OptT η q p x z (!r)

/-- Where the debtor is never indifferent under an optimal sanction, the tie rule does not matter. -/
lemma onlyT_of {η : ℝ} (hn : ∀ q p x z r, W.Opt η q p x z r → ¬ W.D.Best (!r) (W.D.y0 + (p * x - W.C x))) {r : Bool}
    (h : W.Only η r) : W.OnlyT η r := by
  have toT : ∀ {q p x z r}, W.Opt η q p x z r → W.OptT η q p x z r := by
    intro q p x z r ho
    refine ⟨⟨ho.1, fun e => ?_⟩, fun q' p' x' z' r' h' => ho.2 _ _ _ _ _ h'.1⟩
    subst e
    exact hn _ _ _ _ _ ho
  obtain ⟨⟨q, p, x, z, ho⟩, hno⟩ := h
  refine ⟨⟨q, p, x, z, toT ho⟩, ?_⟩
  rintro ⟨q', p', x', z', h'⟩
  exact hno ⟨q', p', x', z', h'.1.1, fun q'' p'' x'' z'' r'' h'' => (ho.2 _ _ _ _ _ h'').trans (h'.2 _ _ _ _ _ (toT ho).1)⟩

/-- **No reversal if free revenue is small.** The debtor defaults without sanctions. If
its net oil revenue without sanctions is at most the excess `φ0 - κ` of the date 0 cost of default over the payment due, the outcome changes at most once, from repayment to default. -/
theorem no_reversal_primitive (h : W.Regular pf xf zf) (h0 : ¬ W.Free pf xf true)
    (hv : pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ) : ¬ Changes W.Only 1 false ∧ ¬ Changes W.Only 2 true := by
  have reg := game_regular h
  have h0' : ¬ (game W xf).D.Best true ((game W xf).res (game W xf).x0) := fun a => h0 ((free_iff h true).1 a)
  have hfree : (game W xf).Adm (game W xf).x0 false := by simpa using Game.adm_other reg (r := true) (Game.mem_x0 reg) h0'
  rw [changes_iff h, changes_iff h]
  refine Game.changes_of_no_return fun η₁ η₂ h1 h12 o1 o2 => Game.no_reversal reg hfree (fun y hy => ?_) h1 h12 o1 o2
  have e : (game W xf).ρ (game W xf).x0 = pf * xf - W.C xf := by
    show W.price xf * xf - W.C xf = _
    rw [price_free h]
  have h2 := reg.ρ_nonneg y hy.1
  have h3 : (game W xf).D = W.D := rfl
  simp only [Debtor.war, Debtor.now, Game.res, Bool.false_eq_true, ite_false, ite_true, e, h3]
  linarith

end World

open World

/-- **No bound beyond that point.** For every `ε > 0` there is one economy in which net oil revenue without sanctions exceeds the cost
difference by at most `ε` and the outcome changes any number of times, also if an indifferent debtor repays. -/
theorem unbounded {ε : ℝ} (hε : 0 < ε) : ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧
    ¬ W.Free pf xf true ∧ pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε ∧ ∀ n r, Changes W.Only n r ∧ Changes W.OnlyT n r := by
  obtain ⟨a, ha, ha1, hae⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ^ 2 / 4 ≤ ε := by
    refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, ?_⟩
    have h1 : 0 < min 1 ε := lt_min one_pos hε
    nlinarith [min_le_left 1 ε, min_le_right 1 ε]
  obtain ⟨W, pf, xf, zf, h, h1, -, h3, hG, h4, h5, h6⟩ := endless_changes ha ha1
  have hG' : W.G = id := funext hG
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / a)
  have key : ∀ k : ℕ, N ≤ k → (Even k → W.Only k false ∧ W.OnlyT k false) ∧ (Odd k → W.Only k true ∧ W.OnlyT k true) := fun k hk => by
    obtain ⟨c1, c2, c3⟩ := h6 k (hN.trans (Nat.cast_le.2 hk))
    exact ⟨fun e => ⟨c1 e, onlyT_of c3 (c1 e)⟩, fun e => ⟨c2 e, onlyT_of c3 (c2 e)⟩⟩
  have hfree : pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε := by
    -- without sanctions the debtor has some optimal decision, so the bound on revenue applies
    have reg := game_regular h
    rcases Game.adm_nonempty reg _ (Game.mem_x0 reg) with H | H
    · exact absurd ((free_iff h true).1 H.2) h4
    · have := (h5 _ _ _ _ _ (play_of_adm h H)).2
      change W.price xf * xf - W.C xf ≤ _ at this
      rw [price_free h] at this
      linarith
  refine ⟨W, pf, xf, zf, h, ⟨by rw [hG']; exact strictMono_id, by rw [hG']; exact continuous_id, h3⟩, h1, h4, hfree, fun n r => ?_⟩
  -- an index shift with the right parity
  obtain ⟨M, hM, hpar⟩ : ∃ M, N ≤ M ∧ (Even M ↔ r = false) := by
    cases r
    · exact ⟨2 * N, by omega, by simp⟩
    · exact ⟨2 * N + 1, by omega, by simp⟩
  have val : ∀ i : ℕ, W.Only ((i + M : ℕ) : ℝ) (if Even i then r else !r) ∧ W.OnlyT ((i + M : ℕ) : ℝ) (if Even i then r else !r) := by
    intro i
    obtain ⟨k1, k2⟩ := key (i + M) (by omega)
    cases r
    · have hE : Even M := hpar.2 rfl
      rcases Nat.even_or_odd i with e | e
      · rw [ite_eq_left e]; exact k1 (e.add hE)
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]; exact k2 (e.add_even hE)
    · have hO : Odd M := Nat.not_even_iff_odd.1 fun e => absurd (hpar.1 e) (by decide)
      rcases Nat.even_or_odd i with e | e
      · rw [ite_eq_left e]; exact k2 (e.add_odd hO)
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]; exact k1 (e.add_odd hO)
  exact ⟨⟨fun i => ((i + M : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega : i + M < j + M), Nat.cast_nonneg _, fun i _ => (val i).1⟩,
    ⟨fun i => ((i + M : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega : i + M < j + M), Nat.cast_nonneg _, fun i _ => (val i).2⟩⟩

/-! ### From explicit weights to `Changes` -/

lemma changes_one {O : ℝ → Bool → Prop} {r : Bool} {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (ha : O a r) (hb : O b (!r)) :
    Changes O 1 r := by
  refine ⟨fun i => if i = 0 then a else b, fun i j hij hj => ?_, by simpa using h0, fun i hi => ?_⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa using hab
  · interval_cases i
    · simpa using ha
    · simpa using hb

lemma changes_two {O : ℝ → Bool → Prop} {r : Bool} {a b c : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (ha : O a r)
    (hb : O b (!r)) (hc : O c r) : Changes O 2 r := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun i j hij hj => ?_, by simpa using h0, fun i hi => ?_⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    · simpa using hab
    · simpa using hab.trans hbc
    · simpa using hbc
  · interval_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc

lemma changes_three {O : ℝ → Bool → Prop} {r : Bool} {a b c d : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : O a r) (hb : O b (!r)) (hc : O c r) (hd : O d (!r)) : Changes O 3 r := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d, fun i j hij hj => ?_, by simpa using h0,
    fun i hi => ?_⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    all_goals simp
    all_goals linarith
  · interval_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · have : ¬ Even 3 := by decide
      simpa [this] using hd

/-- Whether a debtor of the linear family is willing to repay without sanctions. -/
lemma Lin.free_iff_lin {l : Lin} (h : l.Ok) (r : Bool) : l.world.Free (l.A - l.cap) l.cap r ↔
    if r then 0 ≤ l.Δ * (l.cap * (l.A - l.cap) - l.rh) else l.Δ * (l.cap * (l.A - l.cap) - l.rh) ≤ 0 := by
  have := Lin.best_iff h (v := l.cap * (l.A - l.cap)) (mul_nonneg h.cap0.le (by linarith [h.capA])) r
  unfold World.Free
  have e : (l.A - l.cap) * l.cap - l.world.C l.cap = l.cap * (l.A - l.cap) := by
    show (l.A - l.cap) * l.cap - 0 = _; ring
  rw [e]; exact this

/-- **How often can the outcome change?** For every economy that satisfies the standing assumptions, by the date 0
costs of the two decisions and by the decision of the debtor without sanctions. `Changes W.Only n r`: there are `n + 1`
increasing weights with a unique outcome each, alternating and starting with `r`.

1. Payment due above the date 0 cost of default, repayment without sanctions: never from default to repayment,
   at most one change. One change occurs.
2. Payment due above the date 0 cost of default, default without sanctions: at most two changes, and only as default,
   repayment, default. Two changes occur.
3. Payment due below the date 0 cost of default, repayment without sanctions (strictly preferred): at most two changes, and only as
   repayment, default, repayment. Two changes occur.
4. Payment due below the date 0 cost of default, default without sanctions: at most one change, from repayment to default, if
   net oil revenue without sanctions is at most the cost difference. No bound as soon as revenue exceeds it by any `ε > 0`:
   one economy then has any number of changes, under either rule for an indifferent debtor.
5. Equal date 0 costs: no change. -/
theorem answer :
    ((∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.φ0 < W.D.κ → W.Free pf xf true →
        ¬ Changes W.Only 1 false ∧ ¬ Changes W.Only 2 true) ∧
      ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.φ0 < W.D.κ ∧ W.Free pf xf true ∧ Changes W.Only 1 true) ∧
    ((∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.φ0 < W.D.κ → ¬ W.Free pf xf true →
        ¬ Changes W.Only 2 true ∧ ¬ Changes W.Only 3 false) ∧
      ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.φ0 < W.D.κ ∧ ¬ W.Free pf xf true ∧ Changes W.Only 2 false) ∧
    ((∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.κ < W.D.φ0 → ¬ W.Free pf xf false →
        ¬ Changes W.Only 2 false ∧ ¬ Changes W.Only 3 true) ∧
      ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧ ¬ W.Free pf xf false ∧ Changes W.Only 2 true) ∧
    ((∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.κ < W.D.φ0 → ¬ W.Free pf xf true →
        pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ → ¬ Changes W.Only 1 false ∧ ¬ Changes W.Only 2 true) ∧
      ∀ ε > 0, ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧ ¬ W.Free pf xf true ∧
        pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε ∧ ∀ n r, Changes W.Only n r ∧ Changes W.OnlyT n r) ∧
    ∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.κ = W.D.φ0 → ∀ r, ¬ Changes W.Only 1 r := by
  have st : ∀ l : Lin, 0 < l.world.claims → l.world.Strict := fun l hl => ⟨strictMono_id, continuous_id, hl⟩
  refine ⟨⟨fun W pf xf zf h => (bounds h).1, ?_⟩, ⟨fun W pf xf zf h => (bounds h).2.1, ?_⟩, ⟨fun W pf xf zf h => (bounds h).2.2.1, ?_⟩,
    ⟨fun W pf xf zf h _ h2 h3 => no_reversal_primitive h h2 h3, fun ε hε => unbounded hε⟩, fun W pf xf zf h => (bounds h).2.2.2⟩
  · obtain ⟨-, a, b⟩ := Lin.pattern_mid
    refine ⟨Lin.mid.world, _, _, _, Lin.world_regular Lin.mid_ok, st _ ?_, ?_, (Lin.free_iff_lin Lin.mid_ok true).2 ?_,
      changes_one (a := 0) (b := 2) le_rfl two_pos (a 0 le_rfl (by norm_num)) (b 2 (by norm_num))⟩ <;>
      norm_num [Lin.mid, Lin.world, Lin.debtor, World.claims]
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_DRD
    have ok := Lin.front_ok (α := 1 / 11) (by norm_num)
    refine ⟨(Lin.front (1 / 11)).world, _, _, _, Lin.world_regular ok, st _ ?_, ?_, fun hf => ?_,
      changes_two (a := 0) (b := 1) (c := 2) le_rfl one_pos one_lt_two (a 0 le_rfl (by norm_num)) (b 1 (by norm_num) (by norm_num))
        (c 2 (by norm_num))⟩
    · norm_num [Lin.front, Lin.world, Lin.debtor, World.claims]
    · norm_num [Lin.front, Lin.world, Lin.debtor]
    · have := (Lin.free_iff_lin ok true).1 hf
      norm_num [Lin.front] at this
  · obtain ⟨-, a, b, c⟩ := Lin.pattern_RDR
    refine ⟨Lin.back.world, _, _, _, Lin.world_regular Lin.back_ok, st _ ?_, ?_, fun hf => ?_,
      changes_two (a := 0) (b := 1) (c := 2) le_rfl one_pos one_lt_two (a 0 le_rfl (by norm_num)) (b 1 (by norm_num) (by norm_num))
        (c 2 (by norm_num))⟩
    · norm_num [Lin.back, Lin.world, Lin.debtor, World.claims]
    · norm_num [Lin.back, Lin.world, Lin.debtor]
    · have := (Lin.free_iff_lin Lin.back_ok false).1 hf
      norm_num [Lin.back] at this

/-- **Well-behaved primitives: three is the exact bound** in the case without a general bound, and the longest pattern is
repayment, default, repayment, default. The only extra premise is that total demand is concave in the price; damage is any increasing function. -/
theorem answer_well_behaved :
    (∀ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf → W.D.κ < W.D.φ0 → ¬ W.Free pf xf true →
      W.ConcaveTotal pf → ¬ Changes W.Only 4 true ∧ ¬ Changes W.Only 3 false) ∧
    ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧ ¬ W.Free pf xf true ∧
      W.ConcaveTotal pf ∧ Changes W.Only 3 true := by
  refine ⟨fun W pf xf zf h h1 h2 h3 => three_changes_primitive h h1 h2 h3, ?_⟩
  obtain ⟨-, a, b, c, d⟩ := Lin.pattern_RDRD
  have ok := Lin.back3_ok
  have reg := Lin.world_regular ok
  refine ⟨Lin.back3.world, _, _, _, reg, ⟨strictMono_id, continuous_id, ?_⟩, ?_, fun hf => ?_,
    concaveTotal_of_inelastic (zf := 1) reg.free.price (fun p z h1 h2 hb => ?_) ?_,
    changes_three (a := 0) (b := 1 / 10) (c := 1 / 2) (d := 2) le_rfl (by norm_num) (by norm_num) (by norm_num) (a 0 le_rfl (by norm_num))
      (b _ (by norm_num) (by norm_num)) (c _ (by norm_num) (by norm_num)) (d 2 (by norm_num))⟩
  · norm_num [Lin.back3, Lin.world, Lin.debtor, World.claims]
  · norm_num [Lin.back3, Lin.world, Lin.debtor]
  · have := (Lin.free_iff_lin ok true).1 hf
    norm_num [Lin.back3] at this
  · -- the choke price is 12, below the value of oil
    have e : Lin.back3.world.price 0 = 12 := by
      refine (price_unique reg (x := 0) (p := 12) (z := 1) ⟨le_rfl, ok.cap0.le⟩ (by norm_num) ?_ ?_).symm
      · exact (Lin.buys_iff ok (by norm_num) (by norm_num [Lin.back3]) 1).2 rfl
      · show (1:ℝ) + (12 - 12 - 1) = 0; norm_num
    rw [e] at h2
    have h1' : 0 < p := lt_of_lt_of_le (by norm_num [Lin.back3]) h1
    exact (Lin.buys_iff ok h1' (by norm_num [Lin.back3]; linarith) z).1 hb
  · refine ⟨convex_Ioi _, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
    show s * (12 - x - 1) + t * (12 - y - 1) = 12 - (s * x + t * y) - 1
    linear_combination 11 * hst

end QR01
