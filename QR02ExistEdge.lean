import QR02ExistCore
import QR01Controls

/-!
The default side is relatively open. Under expensive default all missing
boundary choices are genuine indifferences. The converse need not hold.
-/
open Set QR02.Existence
namespace QR01.Game

/-- Quantities inducing default under priority for repayment. -/
def DT (g : Game) : Set ℝ := {x | g.AdmT x false}

/-- Missing default policies, including any affordability boundary. -/
def ET (g : Game) : Set ℝ := {x | g.Adm x true} ∩ closure g.DT

variable {g : Game}

lemma dt_miss {x : ℝ} (hx : x ∈ g.DT) : ¬g.D.Best true (g.res x) := by
  simpa using hx.2

lemma dt_closed_sub (g : Game) : closure g.DT ⊆ Icc 0 g.x0 :=
  closure_minimal (fun _ hx => hx.1) isClosed_Icc

lemma dt_compact (g : Game) : IsCompact (closure g.DT) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure g.dt_closed_sub

lemma dt_cover (g : Game) : Icc 0 g.x0 ⊆ {x | g.Adm x true} ∪ closure g.DT := by
  intro x hx
  by_cases ht : g.D.Best true (g.res x)
  · exact Or.inl ⟨hx, ht⟩
  · exact Or.inr (subset_closure (s := g.DT) ⟨hx, by simpa using ht⟩)

lemma et_last_R (h : g.Regular) (hf : ¬g.D.Best true (g.res g.x0))
    (hr : ∃ x, g.Adm x true) :
    ∃ b, IsGreatest {x | g.Adm x true} b ∧ b ∈ g.ET := by
  obtain ⟨b, hb, hb'⟩ := lastEdge (repay_compact h) isClosed_closure
    (fun x hx => hx.1) g.dt_cover hr (subset_closure (s := g.DT) ⟨mem_x0 h, by simpa using hf⟩)
  exact ⟨b, hb, hb.1, hb'⟩

lemma et_last_D (h : g.Regular) (hf : g.D.Best true (g.res g.x0))
    (hd : g.DT.Nonempty) :
    ∃ b, IsGreatest (closure g.DT) b ∧ b ∈ g.ET := by
  obtain ⟨b, hb, hb'⟩ := lastEdge g.dt_compact (repay_compact h).isClosed
    g.dt_closed_sub (by rw [union_comm]; exact g.dt_cover)
    (hd.mono subset_closure) ⟨mem_x0 h, hf⟩
  exact ⟨b, hb, hb', hb.1⟩

lemma et_last (h : g.Regular) (hr : ∃ x, g.Adm x true) (hd : g.DT.Nonempty) :
    ∃ b, IsGreatest g.ET b := by
  by_cases hf : g.D.Best true (g.res g.x0)
  · obtain ⟨b, hb, he⟩ := et_last_D h hf hd
    exact ⟨b, he, fun _ hx => hb.2 hx.2⟩
  · obtain ⟨b, hb, he⟩ := et_last_R h hf hr
    exact ⟨b, he, fun _ hx => hb.2 hx.1⟩

lemma dt_close_adm (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    {x : ℝ} (hx : x ∈ closure g.DT) : g.Adm x false := by
  have hs : g.DT ⊆ {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)} :=
    fun _ hy => Or.inl (admT_adm h hy)
  rcases closure_minimal hs (default_compact h).isClosed hx with hd | ⟨hy, he⟩
  · exact hd
  · have hz := feasible_default h hy
    simp only [Debtor.Feasible, Debtor.war, Debtor.now, ite_true, Bool.false_eq_true,
      ite_false] at hz he
    linarith

lemma rd_res (h : g.Regular) (hk : g.D.κ < g.D.φ0) {x y : ℝ}
    (hr : g.Adm x true) (hd : g.Adm y false) : g.res x ≤ g.res y := by
  have hcost : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hk
  exact le_of_not_gt fun hlt => (Debtor.best_strict h.debtor hcost hd.2 hlt).2 hr.2

lemma rd_strict_res (h : g.Regular) (hk : g.D.κ < g.D.φ0) {x y : ℝ}
    (hr : g.Adm x true) (hd : y ∈ g.DT) : g.res x < g.res y := by
  exact lt_of_le_of_ne (rd_res h hk hr (admT_adm h hd)) fun he =>
    dt_miss hd (by rw [← he]; exact hr.2)

/-- Every indifference, even an isolated one, has the same resource level as
    any missing default boundary when default costs more at date 0. -/
lemma et_tie_res (h : g.Regular) (hk : g.D.κ < g.D.φ0) {x b : ℝ}
    (hr : g.Adm x true) (hd : g.Adm x false) (hb : b ∈ g.ET) : g.res x = g.res b :=
  le_antisymm (rd_res h hk hr (dt_close_adm h hk hb.2)) (rd_res h hk hb.1 hd)

lemma et_tie_pay (h : g.Regular) (hk : g.D.κ < g.D.φ0) (η : ℝ) {x b : ℝ}
    (hr : g.Adm x true) (hd : g.Adm x false) (hb : b ∈ g.ET) (hxb : x ≤ b) :
    g.pay η x false ≤ g.pay η b false := by
  unfold pay harm
  rw [et_tie_res h hk hr hd hb]
  linarith [h.S_mono hr.1 hb.1.1 hxb]

lemma optT_dclosure (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) {η x : ℝ} {r : Bool} (ho : g.OptT η x r)
    {b : ℝ} (hb : b ∈ closure g.DT) : g.pay η b false ≤ g.pay η x r :=
  onClosure ((pay_cont h hS hG η false).mono g.dt_closed_sub) (fun _ hy => ho.2 _ false hy) b hb

lemma repay_dominates_T (h : g.Regular) (hk : g.D.φ0 ≤ g.D.κ)
    {η : ℝ} (he : 0 ≤ η) (x : ℝ) : g.pay η x false ≤ g.pay η x true := by
  have hh : g.harm x true ≤ g.harm x false := h.G_mono (by
    simp only [Debtor.war, Debtor.now, ite_true, Bool.false_eq_true, ite_false]; linarith)
  simp only [pay, claim, Bool.false_eq_true, ite_false, ite_true]
  linarith [mul_le_mul_of_nonneg_left hh he, h.L_nonneg]

/-- When free trade induces strict default, even isolated ties that cannot be
    approximated by defaults are weakly dominated by the rightmost missing policy. -/
theorem optT_to_opt_free_D (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hf : ¬g.D.Best true (g.res g.x0))
    {η x : ℝ} {r : Bool} (he : 0 ≤ η) (ho : g.OptT η x r) : g.Opt η x r := by
  refine ⟨admT_adm h ho.1, fun y s ha => ?_⟩
  cases s
  · by_cases ht : g.D.Best true (g.res y)
    · have hr : g.Adm y true := ⟨ha.1, ht⟩
      rcases le_or_gt g.D.φ0 g.D.κ with hk | hk
      · exact (repay_dominates_T h hk he y).trans (ho.2 y true hr)
      obtain ⟨b, hb, hb'⟩ := et_last_R h hf ⟨y, hr⟩
      exact (et_tie_pay h hk η hr ha hb' (hb.2 hr)).trans (optT_dclosure h hS hG ho hb'.2)
    · exact ho.2 y false ⟨ha.1, by simpa using ht⟩
  · exact ho.2 y true ha

/-- If a default is optimal at positive weight when repayment is allowed
    at free trade, its surplus and damage must be flat up to the limiting
    default. It then weakly dominates all actual defaults at every weight. -/
theorem free_R_tie_chain (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hk : g.D.κ < g.D.φ0) (hf : g.D.Best true (g.res g.x0))
    {η x : ℝ} (he : 0 < η) (ho : g.OptT η x false) :
    ∃ b, g.Adm b true ∧ x < b ∧ g.ρ b < g.ρ x ∧ g.S b = g.S x ∧
      g.harm b false = g.harm x false ∧
      ∀ y, g.AdmT y false → g.S y ≤ g.S x ∧ g.harm x false ≤ g.harm y false := by
  obtain ⟨b, hb, hb'⟩ := et_last_D h hf ⟨x, ho.1⟩
  have hr : g.Adm b true := hb'.1
  have hx : x ∈ g.DT := ho.1
  have hxb : x < b := lt_of_le_of_ne (hb.2 (subset_closure hx)) fun heq =>
    dt_miss hx (by rw [heq]; exact hr.2)
  have hres := rd_strict_res h hk hr hx
  have hs := h.S_mono hx.1 hr.1 hxb.le
  have hh : g.harm b false ≤ g.harm x false := h.G_mono (war_mono hres.le)
  have hp := optT_dclosure h hS hG ho hb.1
  unfold pay at hp
  have es : g.S b = g.S x := by linarith [mul_le_mul_of_nonneg_left hh he.le]
  have eh : g.harm b false = g.harm x false := by
    apply hh.eq_of_not_lt
    intro hlt
    linarith [mul_lt_mul_of_pos_left hlt he]
  refine ⟨b, hr, hxb, (by unfold res at hres; linarith), es, eh, ?_⟩
  intro y hy
  rw [← es, ← eh]
  exact ⟨h.S_mono hy.1 hr.1 (hb.2 (subset_closure hy)),
    h.G_mono (war_mono (rd_strict_res h hk hr hy).le)⟩

theorem strict_G_free_R (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0))
    (hG : Continuous g.G) (hGs : StrictMono g.G) (hk : g.D.κ < g.D.φ0)
    (hf : g.D.Best true (g.res g.x0)) {η x : ℝ} (he : 0 < η) : ¬g.OptT η x false := by
  intro ho
  obtain ⟨b, _, _, hρ, _, heq, _⟩ := free_R_tie_chain h hS hG hk hf he ho
  have hlt : g.harm b false < g.harm x false := hGs (by unfold Debtor.war res; linarith)
  exact hlt.ne heq

end QR01.Game
