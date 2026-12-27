import QR01TypeOne

/-!
# Q-R01, exact conditions when the debtor does not take the costly decision without sanctions

`r` is the decision that costs more at date 0: repayment if `φ0 < κ`, default if `κ < φ0`. A rich debtor takes
it, a poor one does not. If the debtor does not take it at the free quantity, a limit can induce it only by
raising the revenue of the exporter through the oil price, and one limit is best for that purpose.
The *embargo test* asks what a debtor with oil revenue equal to the cost difference would do.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- The best way to induce `r`: the largest quantity at which the debtor is just willing to take it. -/
structure Pivot (g : Game) (r : Bool) (xh : ℝ) : Prop where
  adm : g.Adm xh r
  last : ∀ x, g.Adm x r → x ≤ xh ∧ g.res xh ≤ g.res x

/-- The embargo test for `r`: with oil revenue equal to the cost difference the debtor is willing to take `r`. -/
def Test (g : Game) (r : Bool) : Prop := g.D.Best r (g.D.y0 + (g.D.now r - g.D.now (!r)))

lemma test_true : g.Test true ↔ g.Passes := by
  unfold Test Passes Debtor.now; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]

lemma claim_le (h : g.Regular) (r : Bool) : 0 ≤ g.claim r ∧ g.claim r ≤ g.L := by
  have := h.L_nonneg
  cases r <;> simp [claim, this]

lemma harm_low (h : g.Sharp) (r : Bool) {x : ℝ} (hx : x ∈ Icc 0 g.x0) : g.harm 0 r ≤ g.harm x r := by
  refine h.reg.G_mono ?_
  have := h.reg.ρ_nonneg x hx
  unfold Debtor.war res
  rw [h.ρ_zero]; linarith

/-- The quantities at which the costly decision is optimal form a compact set. -/
lemma adm_compact (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) : IsCompact {x | g.Adm x r} := by
  cases r
  · have e : {x | g.Adm x false} = {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)} := by
      ext x
      simp only [mem_ofPred_eq]
      refine ⟨Or.inl, fun hx => hx.elim id fun ⟨a, b⟩ => ?_⟩
      have h1 := feasible_default h a
      unfold Debtor.Feasible Debtor.war at h1
      unfold Debtor.war at b
      simp only [Bool.not_false] at hr
      linarith
    rw [e]; exact default_compact h
  · exact repay_compact h

theorem exists_pivot (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0))
    (he : ∃ x, g.Adm x r) : ∃ xh, g.Pivot r xh := by
  obtain ⟨y, hy, hmin⟩ := (adm_compact h hr).exists_isMinOn he ((res_cont h).mono fun x hx => hx.1)
  have hy : g.Adm y r := hy
  have hmin : ∀ x, g.Adm x r → g.res y ≤ g.res x := fun x hx => hmin hx
  have low : g.res g.x0 ≤ g.res y := by
    by_contra hc
    exact h0 (Debtor.best_up h.debtor hr hy.2 (not_le.1 hc).le)
  have hK : IsCompact {x ∈ Icc 0 g.x0 | g.res x = g.res y} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    exact isClosed_Icc.isClosed_eq (res_cont h) continuousOn_const
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨y, hy.1, rfl⟩ continuousOn_id
  refine ⟨z, ⟨hz.1, by rw [hz.2]; exact hy.2⟩, fun x hx => ⟨?_, by rw [hz.2]; exact hmin x hx⟩⟩
  obtain ⟨w, hw, ew⟩ := exists_quantity h hx.1 (m := g.res y) (by
    rw [uIcc_of_ge (low.trans (hmin x hx))]; exact ⟨low, hmin x hx⟩)
  exact hw.1.trans (hmax (a := w) ⟨⟨hx.1.1.trans hw.1, hw.2⟩, ew⟩)

/-- The pivot is at least as good as every other outcome `r`, for every weight. -/
lemma pivot_best (h : g.Regular) {r : Bool} {xh : ℝ} (hp : g.Pivot r xh) {x η : ℝ} (hη : 0 ≤ η) (hx : g.Adm x r) :
    g.pay η x r ≤ g.pay η xh r := by
  obtain ⟨a, b⟩ := hp.last x hx
  have s := h.S_mono hx.1 hp.adm.1 a
  have w : g.harm xh r ≤ g.harm x r := h.G_mono (war_mono b)
  unfold pay
  nlinarith [mul_le_mul_of_nonneg_left w hη]

/-- `r` is an optimal outcome exactly when no play with the other outcome beats the pivot. -/
lemma out_iff_pivot (h : g.Regular) {r : Bool} {xh : ℝ} (hp : g.Pivot r xh) {η : ℝ} (hη : 0 ≤ η) :
    g.Out η r ↔ ∀ x, g.Adm x (!r) → g.pay η x (!r) ≤ g.pay η xh r := by
  constructor
  · rintro ⟨y, hy, hb⟩ x hx
    exact (hb _ _ hx).trans (pivot_best h hp hη hy)
  · intro H
    refine ⟨xh, hp.adm, fun x' r' hx' => ?_⟩
    by_cases e : r' = r
    · subst e; exact pivot_best h hp hη hx'
    · have e' : r' = !r := by cases r <;> cases r' <;> simp_all
      subst e'; exact H _ hx'

lemma other_exists (h : g.Sharp) {r : Bool} {η : ℝ} (hη : 0 ≤ η) (hno : ¬ g.Out η r) : g.Only η (!r) := by
  have := exists_opt h.reg h.S_cont h.G_cont hη
  refine ⟨?_, by rwa [Bool.not_not]⟩
  cases r
  · exact this.resolve_right hno
  · exact this.resolve_left hno

/-- If no limit induces `r`, the other decision is the outcome at every weight. -/
lemma never (h : g.Sharp) {r : Bool} (hr : ∀ x, ¬ g.Adm x r) {η : ℝ} (hη : 0 ≤ η) : g.Only η (!r) :=
  other_exists h hη fun ⟨x, hx, _⟩ => hr x hx

lemma adm_other (h : g.Regular) {r : Bool} {x : ℝ} (hx : x ∈ Icc 0 g.x0) (h0 : ¬ g.D.Best r (g.res x)) :
    g.Adm x (!r) := by
  have := adm_nonempty h x hx
  cases r
  · exact this.resolve_right fun a => h0 a.2
  · exact this.resolve_left fun a => h0 a.2

/-- Without any weight on the war the sanctioning country induces `r` exactly when this covers the oil
surplus lost, net of the change in claims. -/
lemma start_iff (h : g.Sharp) {r : Bool} (h0 : ¬ g.D.Best r (g.res g.x0)) {xh : ℝ} (hp : g.Pivot r xh) :
    g.Out 0 r ↔ g.S g.x0 + g.claim (!r) ≤ g.S xh + g.claim r := by
  rw [out_iff_pivot h.reg hp le_rfl]
  have a0 := adm_other h.reg (mem_x0 h.reg) h0
  constructor
  · intro H
    have := H _ a0
    unfold pay at this
    linarith
  · intro H x hx
    have := h.reg.S_mono hx.1 (mem_x0 h.reg) hx.1.2
    unfold pay
    linarith

/-- The embargo test in terms of the pivot. -/
lemma test_iff (h : g.Regular) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0)) {xh : ℝ}
    (hp : g.Pivot r xh) : g.Test r ↔ g.res xh ≤ g.D.y0 + (g.D.now r - g.D.now (!r)) := by
  constructor
  · intro hE
    by_contra hc
    have low : g.res g.x0 ≤ g.D.y0 + (g.D.now r - g.D.now (!r)) := by
      by_contra hc'
      exact h0 (Debtor.best_up h.debtor hr hE (not_le.1 hc').le)
    obtain ⟨z, hz, ez⟩ := exists_quantity h hp.adm.1 (m := g.D.y0 + (g.D.now r - g.D.now (!r))) (by
      rw [uIcc_of_ge (low.trans (not_le.1 hc).le)]; exact ⟨low, (not_le.1 hc).le⟩)
    have := (hp.last z ⟨⟨hp.adm.1.1.trans hz.1, hz.2⟩, by rw [ez]; exact hE⟩).2
    rw [ez] at this
    exact hc this
  · intro hc
    exact Debtor.best_up h.debtor hr hp.adm.2 hc

lemma res_zero (h : g.Sharp) : g.res 0 = g.D.y0 := by unfold res; rw [h.ρ_zero]; ring

/-- If the debtor fails the embargo test, a full embargo leads to the other decision and to less damage
than the pivot. -/
lemma embargo_other (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (hE : ¬ g.Test r) {xh : ℝ}
    (hp : g.Pivot r xh) : g.Adm 0 (!r) ∧ g.harm 0 (!r) < g.harm xh r := by
  have key : ∀ m, g.D.Best r m → g.D.y0 + (g.D.now r - g.D.now (!r)) < m := fun m hm => by
    by_contra hc
    exact hE (Debtor.best_up h.reg.debtor hr hm (not_lt.1 hc))
  constructor
  · refine adm_other h.reg (zero_mem h.reg) fun a => ?_
    have := key _ a
    rw [res_zero h] at this
    linarith
  · refine h.G_strict ?_
    have := key _ hp.adm.2
    unfold Debtor.war
    rw [res_zero h]; linarith

/-- If the debtor fails the embargo test, `r` is not an optimal outcome for large weights. -/
lemma eventually_other (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (hE : ¬ g.Test r) {xh : ℝ}
    (hp : g.Pivot r xh) : ∃ N, 0 ≤ N ∧ ∀ η, N < η → g.Only η (!r) := by
  obtain ⟨a0, hlt⟩ := embargo_other h hr hE hp
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g.harm xh r - g.harm 0 (!r) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have s0 := h.reg.S_mono (zero_mem h.reg) (mem_x0 h.reg) h.reg.x0_nonneg
  have hN0 : 0 ≤ (g.S g.x0 + g.L - g.S 0) / δ := div_nonneg (by linarith [h.reg.L_nonneg]) hδ0.le
  refine ⟨_, hN0, fun η hη => other_exists h (hN0.trans hη.le) fun ho => ?_⟩
  have h1 := (out_iff_pivot h.reg hp (hN0.trans hη.le)).1 ho 0 a0
  have h2 := h.reg.S_mono hp.adm.1 (mem_x0 h.reg) hp.adm.1.2
  rw [div_lt_iff₀ hδ0, hδ] at hη
  unfold pay at h1
  linarith [(claim_le h.reg r).2, (claim_le h.reg (!r)).1]

/-- If the debtor passes the embargo test strictly, `r` is the only outcome for large weights. -/
lemma eventually_costly (h : g.Sharp) {r : Bool} {xh : ℝ} (hp : g.Pivot r xh)
    (hc : g.res xh < g.D.y0 + (g.D.now r - g.D.now (!r))) : ∃ N, 0 ≤ N ∧ ∀ η, N < η → g.Only η r := by
  have hlt : g.harm xh r < g.harm 0 (!r) := by
    refine h.G_strict ?_
    unfold Debtor.war
    rw [res_zero h]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g.harm 0 (!r) - g.harm xh r := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have s0 := h.reg.S_mono (zero_mem h.reg) (mem_x0 h.reg) h.reg.x0_nonneg
  have hN0 : 0 ≤ (g.S g.x0 + g.L - g.S 0) / δ := div_nonneg (by linarith [h.reg.L_nonneg]) hδ0.le
  refine ⟨_, hN0, fun η hη => ?_⟩
  have hη0 : 0 ≤ η := hN0.trans hη.le
  have hno : ¬ g.Out η (!r) := by
    rintro ⟨x, hx, hb⟩
    have h1 := hb _ _ hp.adm
    have h2 := harm_low h (!r) hx.1
    have h3 := h.reg.S_mono hx.1 (mem_x0 h.reg) hx.1.2
    have h4 := h.reg.S_mono (zero_mem h.reg) hp.adm.1 hp.adm.1.1
    rw [div_lt_iff₀ hδ0, hδ] at hη
    unfold pay at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hη0, (claim_le h.reg r).1, (claim_le h.reg (!r)).2]
  have := other_exists h hη0 hno
  rwa [Bool.not_not] at this

/-- The chord condition: the pivot does not lie below a segment that joins two plays with the other outcome,
and no such play with less damage has a larger gain. All quantities in it are primitives of the game. -/
def Chord (g : Game) (r : Bool) (xh : ℝ) : Prop :=
  (∀ x, g.Adm x (!r) → g.harm x (!r) < g.harm xh r → g.S x + g.claim (!r) ≤ g.S xh + g.claim r) ∧
  ∀ x x', g.Adm x (!r) → g.Adm x' (!r) → g.harm x (!r) < g.harm xh r → g.harm xh r ≤ g.harm x' (!r) →
    (g.S x' + g.claim (!r) - (g.S xh + g.claim r)) * (g.harm xh r - g.harm x (!r)) ≤
      (g.S xh + g.claim r - (g.S x + g.claim (!r))) * (g.harm x' (!r) - g.harm xh r)

/-- **When is the costly decision ever induced?** If the debtor fails the embargo test: exactly under the
chord condition. -/
theorem ever_iff (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (hE : ¬ g.Test r) {xh : ℝ} (hp : g.Pivot r xh) :
    (∃ η, 0 ≤ η ∧ g.Out η r) ↔ g.Chord r xh := by
  obtain ⟨a0, hlt⟩ := embargo_other h hr hE hp
  obtain ⟨A, hA⟩ : ∃ A, A = g.S xh + g.claim r := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => g.S x + g.claim (!r) := ⟨_, rfl⟩
  have hpay : ∀ η x, g.pay η x (!r) ≤ g.pay η xh r ↔ F x - A ≤ η * (g.harm x (!r) - g.harm xh r) := by
    intro η x
    rw [hA, hF]
    unfold pay
    constructor <;> intro H <;> linarith
  have hch : g.Chord r xh ↔ (∀ x, g.Adm x (!r) → g.harm x (!r) < g.harm xh r → F x ≤ A) ∧
      ∀ x x', g.Adm x (!r) → g.Adm x' (!r) → g.harm x (!r) < g.harm xh r → g.harm xh r ≤ g.harm x' (!r) →
        (F x' - A) * (g.harm xh r - g.harm x (!r)) ≤ (A - F x) * (g.harm x' (!r) - g.harm xh r) := by
    rw [hA, hF]; exact Iff.rfl
  rw [hch]
  constructor
  · rintro ⟨η, hη, ho⟩
    rw [out_iff_pivot h.reg hp hη] at ho
    refine ⟨fun x hx hh => ?_, fun x x' hx hx' hh hh' => ?_⟩
    · have := (hpay η x).1 (ho x hx)
      nlinarith [mul_nonneg hη (sub_nonneg.2 hh.le)]
    · have h1 := (hpay η x).1 (ho x hx)
      have h2 := (hpay η x').1 (ho x' hx')
      have e1 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hh.le)
      have e2 := mul_le_mul_of_nonneg_right (by linarith : η * (g.harm xh r - g.harm x (!r)) ≤ A - F x)
        (sub_nonneg.2 hh')
      nlinarith
  · rintro ⟨c1, c2⟩
    obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = insert 0 {t | ∃ x, g.Adm x (!r) ∧ g.harm xh r < g.harm x (!r) ∧
      t = (F x - A) / (g.harm x (!r) - g.harm xh r)} := ⟨_, rfl⟩
    have up : ∀ t ∈ T, ∀ x, g.Adm x (!r) → g.harm x (!r) < g.harm xh r →
        t * (g.harm xh r - g.harm x (!r)) ≤ A - F x := by
      intro t ht x hx hh
      rw [hT] at ht
      rcases ht with rfl | ⟨x', hx', hh', rfl⟩
      · linarith [c1 x hx hh]
      · rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hh')]
        exact c2 x x' hx hx' hh hh'.le
    have hd : 0 < g.harm xh r - g.harm 0 (!r) := sub_pos.2 hlt
    have bd : BddAbove T := ⟨(A - F 0) / (g.harm xh r - g.harm 0 (!r)), fun t ht => by
      rw [le_div_iff₀ hd]; exact up t ht 0 a0 hlt⟩
    have h0T : (0:ℝ) ∈ T := by rw [hT]; exact mem_insert _ _
    refine ⟨sSup T, le_csSup bd h0T, (out_iff_pivot h.reg hp (le_csSup bd h0T)).2 fun x hx => (hpay _ x).2 ?_⟩
    rcases lt_trichotomy (g.harm x (!r)) (g.harm xh r) with hh | hh | hh
    · have hd' := sub_pos.2 hh
      have : sSup T ≤ (A - F x) / (g.harm xh r - g.harm x (!r)) :=
        csSup_le ⟨0, h0T⟩ fun t ht => by rw [le_div_iff₀ hd']; exact up t ht x hx hh
      rw [le_div_iff₀ hd'] at this
      nlinarith
    · have := c2 0 x a0 hx hlt hh.ge
      rw [hh, sub_self, mul_zero] at this ⊢
      by_contra hc
      nlinarith [mul_pos (not_le.1 hc) hd]
    · have hd' := sub_pos.2 hh
      have : (F x - A) / (g.harm x (!r) - g.harm xh r) ≤ sSup T :=
        le_csSup bd (by rw [hT]; exact mem_insert_of_mem _ ⟨x, hx, hh, rfl⟩)
      rwa [div_le_iff₀ hd'] at this

/-- The weights at which the costly decision is an optimal outcome form a closed interval. -/
lemma costly_interval (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0)) {xh : ℝ}
    (hp : g.Pivot r xh) : OrdConnected {η | 0 ≤ η ∧ g.Out η r} ∧ IsClosed {η | 0 ≤ η ∧ g.Out η r} := by
  constructor
  · exact ⟨fun a ha b hb t ht => ⟨ha.1.trans ht.1, interval h.reg hr h0 ht.1 ht.2 ha.2 hb.2 ha.1⟩⟩
  · have e : {η | 0 ≤ η ∧ g.Out η r} = Ici 0 ∩ ⋂ x, ⋂ _ : g.Adm x (!r), {η | g.pay η x (!r) ≤ g.pay η xh r} := by
      ext η
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, (out_iff_pivot h.reg hp a).1 b⟩
      · rintro ⟨a, b⟩; exact ⟨a, (out_iff_pivot h.reg hp a).2 b⟩
    rw [e]
    refine isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun _ => ?_)
    refine isClosed_le ?_ ?_ <;> unfold pay <;> fun_prop

/-- **Exact classification when the debtor does not take the costly decision `r` without sanctions.** Suppose
some limit induces `r` and let `xh` be the pivot. Put `Start` for `S x0 + claim (!r) ≤ S xh + claim r`.
* Strict pass of the embargo test: `r` is optimal exactly from some weight `a ≥ 0` on, and it is the only
  outcome for large weights.
* Fail and chord condition: `r` is optimal exactly on an interval `[a, b]`.
* Fail and no chord condition: `r` is never an optimal outcome.
In the first two cases `a = 0` exactly under `Start`. -/
theorem free_other (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0)) {xh : ℝ}
    (hp : g.Pivot r xh) :
    (g.res xh < g.D.y0 + (g.D.now r - g.D.now (!r)) → ∃ a, 0 ≤ a ∧ (∀ η, 0 ≤ η → (g.Out η r ↔ a ≤ η)) ∧
      (a = 0 ↔ g.S g.x0 + g.claim (!r) ≤ g.S xh + g.claim r) ∧ ∃ N, ∀ η, N < η → g.Only η r) ∧
    (¬ g.Test r → g.Chord r xh → ∃ a b, 0 ≤ a ∧ a ≤ b ∧ (∀ η, 0 ≤ η → (g.Out η r ↔ a ≤ η ∧ η ≤ b)) ∧
      (a = 0 ↔ g.S g.x0 + g.claim (!r) ≤ g.S xh + g.claim r)) ∧
    (¬ g.Test r → ¬ g.Chord r xh → ∀ η, 0 ≤ η → g.Only η (!r)) := by
  obtain ⟨hord, hcl⟩ := costly_interval h hr h0 hp
  obtain ⟨A, hA⟩ : ∃ A, A = {η | 0 ≤ η ∧ g.Out η r} := ⟨_, rfl⟩
  rw [← hA] at hord hcl
  have mem : ∀ {η}, η ∈ A ↔ 0 ≤ η ∧ g.Out η r := by intro η; rw [hA]; rfl
  have bd : BddBelow A := ⟨0, fun η hη => (mem.1 hη).1⟩
  have zero : ∀ (ne : A.Nonempty), (sInf A = 0 ↔ g.S g.x0 + g.claim (!r) ≤ g.S xh + g.claim r) := by
    intro ne
    rw [← start_iff h h0 hp]
    constructor
    · intro e
      have := hcl.csInf_mem ne bd
      rw [e] at this; exact (mem.1 this).2
    · intro ho
      exact le_antisymm (csInf_le bd (mem.2 ⟨le_rfl, ho⟩)) (le_csInf ne fun η hη => (mem.1 hη).1)
  refine ⟨fun hc => ?_, fun hE hch => ?_, fun hE hch η hη => ?_⟩
  · obtain ⟨N, hN0, hN⟩ := eventually_costly h hp hc
    have big : ∀ η, N < η → η ∈ A := fun η hη => mem.2 ⟨hN0.trans hη.le, (hN η hη).1⟩
    have ne : A.Nonempty := ⟨N + 1, big _ (by linarith)⟩
    refine ⟨sInf A, le_csInf ne fun η hη => (mem.1 hη).1, fun η hη => ⟨fun ho => csInf_le bd (mem.2 ⟨hη, ho⟩), fun hle => ?_⟩, zero ne,
      N, hN⟩
    exact (mem.1 (hord.out (hcl.csInf_mem ne bd) (big (max η N + 1) (by linarith [le_max_right η N]))
      ⟨hle, by linarith [le_max_left η N]⟩)).2
  · obtain ⟨η0, hη0, ho0⟩ := (ever_iff h hr hE hp).2 hch
    have ne : A.Nonempty := ⟨η0, mem.2 ⟨hη0, ho0⟩⟩
    obtain ⟨N, hN0, hN⟩ := eventually_other h hr hE hp
    have bu : BddAbove A := ⟨N, fun η hη => by
      by_contra hc
      have := (hN η (not_le.1 hc)).2
      rw [Bool.not_not] at this
      exact this (mem.1 hη).2⟩
    refine ⟨sInf A, sSup A, le_csInf ne fun η hη => (mem.1 hη).1, csInf_le_csSup ne bd bu, fun η hη =>
      ⟨fun ho => ⟨csInf_le bd (mem.2 ⟨hη, ho⟩), le_csSup bu (mem.2 ⟨hη, ho⟩)⟩, fun hle => ?_⟩, zero ne⟩
    exact (mem.1 (hord.out (hcl.csInf_mem ne bd) (hcl.csSup_mem ne bu) hle)).2
  · exact other_exists h hη fun ho => hch ((ever_iff h hr hE hp).1 ⟨η, hη, ho⟩)

/-- If default costs more now and the debtor strictly prefers to repay without sanctions, repayment is the
only outcome at weight zero: the interval with default never starts at zero. -/
lemma no_start_default (h : g.Sharp) {xh : ℝ} (hp : g.Pivot false xh) :
    ¬ g.S g.x0 + g.claim (!false) ≤ g.S xh + g.claim false := by
  have := h.reg.S_mono hp.adm.1 (mem_x0 h.reg) hp.adm.1.2
  have := h.L_pos
  simp only [claim, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  linarith

end Game

end QR01
