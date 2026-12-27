import QR02SwitchSmooth

/-!
# Sharpness transfer at finite sets of weights

The center a is independent of the witnesses. The size u is not asserted
to be uniform over infinitely many witnesses. All eligibility, market,
slope and debtor properties are unchanged. Existence and agreement cover
all nonnegative real weights for each chosen perturbation.
-/
noncomputable section
open Set QR02.Switch
namespace QR01
namespace Game

variable {g : Game} {a e : ℝ}

theorem tune_agree (h : g.Regular) (hk : g.D.κ < g.D.φ0) (hr : g.EdgeRise)
    (ha : ∀ x, g.Adm x false → g.Adm x true → g.D.war false (g.res x) = a)
    (he : 0 < e) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (η : ℝ) (hη : 0 ≤ η) :
    (g.edgeTune a e).ExistsT η ∧
    (∀ x r, (g.edgeTune a e).Opt η x r ↔ (g.edgeTune a e).OptT η x r) := by
  have ht := edgeTune_regular h he a
  have fwd : ∀ x r, (g.edgeTune a e).Opt η x r → (g.edgeTune a e).OptT η x r := by
    intro x r ho
    cases r
    · exact ⟨admD_eq.mpr ⟨ho.1.1,tune_opt_strict h hk hr ha he hη ho⟩,
        fun _ _ hy => ho.2 _ _ (admT_adm ht hy)⟩
    · exact optR_to_priority ht ho
  obtain ⟨x,r,ho⟩ : ∃ x r, (g.edgeTune a e).Opt η x r := by
    rcases exists_opt ht hS (smooth_cont a e) hη with ⟨x,hx⟩|⟨x,hx⟩
    · exact ⟨x,true,hx⟩
    · exact ⟨x,false,hx⟩
  have ho' := fwd x r ho
  refine ⟨⟨r,x,ho'⟩,fun y s => ⟨fwd y s,fun hy => ?_⟩⟩
  exact ⟨admT_adm ht hy.1,fun z k hz => (ho.2 z k hz).trans (hy.2 x r ho'.1)⟩

/-- Strictly positive tolerance can be chosen for finitely many witnesses. -/
theorem finite_tol (P : ℕ → ℝ → Prop) {n : ℕ}
    (h : ∀ i ≤ n, ∃ u : ℝ, 0 < u ∧ ∀ e : ℝ, 0 < e → e < u → P i e) :
    ∃ u : ℝ, 0 < u ∧ ∀ e : ℝ, 0 < e → e < u → ∀ i ≤ n, P i e := by
  induction n with
  | zero =>
    obtain ⟨u,hu,hw⟩ := h 0 le_rfl
    exact ⟨u,hu,fun e he he' i hi => Nat.eq_zero_of_le_zero hi ▸ hw e he he'⟩
  | succ n ih =>
    obtain ⟨u,hu,hw⟩ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨v,hv,ht⟩ := h (n+1) le_rfl
    refine ⟨min u v,lt_min hu hv,fun e he he' i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · subst i; exact ht e he (lt_min_iff.mp he').2
    · exact hw e he (lt_min_iff.mp he').1 i (Nat.le_of_lt_succ h')

theorem tune_word (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hid : g.G = id) (hk : g.D.κ < g.D.φ0)
    {n : ℕ} {r : Bool} (hw : Changes g.Only n r) (a : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ e : ℝ, 0 < e → e < u → Changes (g.edgeTune a e).Only n r := by
  obtain ⟨η,hm,h0,ho⟩ := hw
  let P := fun (i : ℕ) (e : ℝ) => (g.edgeTune a e).Only (η i) (if Even i then r else !r)
  have h1 : ∀ i ≤ n, ∃ u : ℝ, 0 < u ∧ ∀ e : ℝ, 0 < e → e < u → P i e := by
    intro i hi
    have hn : 0 ≤ η i := by
      rcases Nat.eq_zero_or_pos i with rfl|hp
      · exact h0
      · exact h0.trans (hm 0 i hp hi).le
    obtain ⟨u,hu,ht⟩ := tune_preserves h hS hid hk hn (ho i hi)
    exact ⟨u,hu,ht a⟩
  obtain ⟨u,hu,hp⟩ := finite_tol P h1
  exact ⟨u,hu,fun e he he' => ⟨η,hm,h0,hp e he he'⟩⟩

theorem priority_word {n : ℕ} {r : Bool} (hw : Changes g.Only n r)
    (he : ∀ η : ℝ, 0 ≤ η → ∀ x r, g.Opt η x r ↔ g.OptT η x r) :
    Changes g.OnlyT n r := by
  obtain ⟨η,hm,h0,ho⟩ := hw
  refine ⟨η,hm,h0,fun i hi => ?_⟩
  have hn : 0 ≤ η i := by
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · exact h0
    · exact h0.trans (hm 0 i hp hi).le
  simpa only [OnlyT,OutT,Only,Out,he _ hn] using ho i hi

end Game
namespace World
variable {W : World} {pf xf zf : ℝ}

def edgeTune (W : World) (a e : ℝ) : World := {W with G := smooth a e}

theorem edgeTune_regular (h : W.Regular pf xf zf) (a : ℝ) {e : ℝ} (he : 0 < e) :
    (W.edgeTune a e).Regular pf xf zf :=
  ⟨h.debtor,h.cost_convex,h.cost_cont,h.cost_zero,h.others,
    ⟨h.free.price,h.free.quantity,h.free.supply,h.free.buys,h.free.clear⟩,
    h.free_unique,h.purchase,h.absorb,(smooth_strict he a).monotone,h.α_nonneg,h.debt_nonneg⟩

theorem tune_game (W : World) (a e xf : ℝ) :
    (W.edgeTune a e).game xf = (W.game xf).edgeTune a e := rfl

structure Joint (W : World) (pf xf zf : ℝ) (n : ℕ) (r : Bool) : Prop where
  regular : W.Regular pf xf zf
  strict : W.Strict
  exists_all : ∀ η : ℝ, 0 ≤ η → ∃ s q p x z, W.OptT η q p x z s
  agree : ∀ η : ℝ, 0 ≤ η → ∀ x s, (W.game xf).Opt η x s ↔ (W.game xf).OptT η x s
  old : Changes W.Only n r
  priority : Changes W.OnlyT n r

theorem recover_patterns (h : W.Regular pf xf zf) (hid : W.G = id) (hk : W.D.κ < W.D.φ0)
    (hL : 0 < W.claims) (hr : (W.game xf).EdgeRise)
    {n : ℕ} {r : Bool} (hw : Changes W.Only n r) :
    ∃ a u : ℝ, 0 < u ∧ ∀ e : ℝ, 0 < e → e < u → (W.edgeTune a e).Joint pf xf zf n r := by
  have hg := game_regular h
  have hs := surplus_cont h
  obtain ⟨a,ha⟩ := Game.exists_threshold hg hk
  obtain ⟨u,hu,hw'⟩ := Game.tune_word hg hs hid hk ((changes_iff h _ _).mp hw) a
  refine ⟨a,u,hu,fun e he he' => ?_⟩
  have ht := edgeTune_regular h a he
  have all := Game.tune_agree hg hk hr ha he hs
  have eq : ∀ η : ℝ, 0 ≤ η → ∀ x s, ((W.edgeTune a e).game xf).Opt η x s ↔
      ((W.edgeTune a e).game xf).OptT η x s := fun η hη => (all η hη).2
  have wt : Changes ((W.edgeTune a e).game xf).Only n r := hw' e he he'
  exact ⟨ht,⟨smooth_strict he a,smooth_cont a e,hL⟩,
    fun η hη => (existsT_iff ht η).mpr (all η hη).1,eq,
    (changes_iff ht n r).mpr wt,(changesT_iff ht n r).mpr (Game.priority_word wt eq)⟩

theorem joint_example (h : W.Regular pf xf zf) (hid : W.G = id) (hk : W.D.κ < W.D.φ0)
    (hL : 0 < W.claims) (hr : (W.game xf).EdgeRise)
    {n : ℕ} {r : Bool} (hw : Changes W.Only n r) :
    ∃ a e : ℝ, 0 < e ∧ (W.edgeTune a e).Joint pf xf zf n r := by
  obtain ⟨a,u,hu,ha⟩ := recover_patterns h hid hk hL hr hw
  exact ⟨a,u/2,half_pos hu,ha _ (half_pos hu) (half_lt_self hu)⟩

end World
end QR01
