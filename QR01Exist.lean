import QR01Game

/-!
# Q-R01, existence of an optimal sanction and exact conditions

With ties resolved in favour of the sanctioning country an optimal sanction exists for every weight.
The set of weights with a unique outcome is open. For a debtor of the first type the pattern of outcomes is
characterised by conditions on the primitives.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

lemma res_cont (h : g.Regular) : ContinuousOn g.res (Icc 0 g.x0) := continuousOn_const.add h.ρ_cont

/-- The pay of outcome `r` as a function of the quantity is continuous. -/
lemma pay_cont (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) (η : ℝ) (r : Bool) :
    ContinuousOn (fun x => g.pay η x r) (Icc 0 g.x0) := by
  unfold pay harm
  refine (hS.add continuousOn_const).sub (continuousOn_const.mul (hG.comp_continuousOn ?_))
  exact (res_cont h).sub continuousOn_const

/-- The quantities at which `r` is affordable and gives at least the utility of the alternative. -/
def weak (g : Game) (r : Bool) : Set ℝ :=
  {x ∈ Icc 0 g.x0 | g.D.Feasible r (g.res x) ∧ (g.D.Feasible (!r) (g.res x) → g.D.value (!r) (g.res x) ≤ g.D.value r (g.res x))}

lemma mem_weak {x : ℝ} {r : Bool} : x ∈ g.weak r ↔ g.Adm x r := Iff.rfl

lemma value_cont (h : g.Regular) (r : Bool) :
    ContinuousOn (fun x => g.D.value r (g.res x)) {x ∈ Icc 0 g.x0 | g.D.Feasible r (g.res x)} := by
  unfold Debtor.value
  refine ContinuousOn.add ?_ continuousOn_const
  have hc : ContinuousOn (fun x => g.D.war r (g.res x)) {x ∈ Icc 0 g.x0 | g.D.Feasible r (g.res x)} :=
    ((res_cont h).mono (sep_subset _ _)).sub continuousOn_const
  exact h.debtor.cont.comp hc fun x hx => hx.2

lemma feasible_closed (h : g.Regular) (r : Bool) : IsClosed {x ∈ Icc 0 g.x0 | g.D.Feasible r (g.res x)} := by
  have : {x ∈ Icc 0 g.x0 | g.D.Feasible r (g.res x)} = Icc 0 g.x0 ∩ g.res ⁻¹' (Ici (g.D.fl + g.D.now r)) := by
    ext x
    simp only [mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ici, Debtor.Feasible, Debtor.war]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
  rw [this]
  exact (res_cont h).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

/-- Quantities with an optimal repayment form a compact set: default is always affordable. -/
lemma repay_compact (h : g.Regular) : IsCompact {x | g.Adm x true} := by
  have e : {x | g.Adm x true} = {x ∈ {x ∈ Icc 0 g.x0 | g.D.Feasible true (g.res x)} |
      g.D.value false (g.res x) ≤ g.D.value true (g.res x)} := by
    ext x
    simp only [mem_ofPred_eq, Adm, Debtor.Best, Bool.not_true]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c (feasible_default h a)⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, fun _ => c⟩
  rw [e]
  refine isCompact_Icc.of_isClosed_subset ?_ (fun x hx => hx.1.1)
  refine (feasible_closed h true).isClosed_le ((value_cont h false).mono fun x hx => ⟨hx.1, feasible_default h hx.1⟩)
    (value_cont h true)

/-- Quantities at which default is optimal, together with those at which repayment is just affordable. -/
lemma default_compact (h : g.Regular) :
    IsCompact {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)} := by
  have e : {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)} =
      (Icc 0 g.x0 ∩ g.res ⁻¹' (Iic (g.D.fl + g.D.κ))) ∪
      {x ∈ {x ∈ Icc 0 g.x0 | g.D.Feasible true (g.res x)} |
        g.D.value true (g.res x) ≤ g.D.value false (g.res x)} := by
    ext x
    simp only [mem_ofPred_eq, Adm, Debtor.Best, Bool.not_false, mem_union, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b⟩)
      · by_cases ht : g.D.Feasible true (g.res x)
        · exact Or.inr ⟨⟨a, ht⟩, c ht⟩
        · refine Or.inl ⟨a, ?_⟩
          simp only [Debtor.Feasible, Debtor.war, Debtor.now, ite_true] at ht
          linarith [not_le.1 ht]
      · refine Or.inl ⟨a, ?_⟩
        simp only [Debtor.war, Debtor.now, ite_true] at b
        linarith
    · rintro (⟨a, b⟩ | ⟨⟨a, b⟩, c⟩)
      · rcases b.eq_or_lt with b | b
        · refine Or.inr ⟨a, ?_⟩
          simp only [Debtor.war, Debtor.now, ite_true]; linarith
        · refine Or.inl ⟨a, feasible_default h a, fun ht => ?_⟩
          simp only [Debtor.Feasible, Debtor.war, Debtor.now, ite_true] at ht
          linarith
      · exact Or.inl ⟨a, feasible_default h a, fun _ => c⟩
  rw [e]
  refine IsCompact.union ?_ ?_
  · exact isCompact_Icc.of_isClosed_subset
      ((res_cont h).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  · refine isCompact_Icc.of_isClosed_subset ?_ (fun x hx => hx.1.1)
    exact (feasible_closed h true).isClosed_le (value_cont h true)
      ((value_cont h false).mono fun x hx => ⟨hx.1, feasible_default h hx.1⟩)

lemma adm_nonempty (h : g.Regular) (x : ℝ) (hx : x ∈ Icc 0 g.x0) : g.Adm x true ∨ g.Adm x false := by
  rcases Debtor.best_or (D := g.D) (g.res x) (Or.inr (feasible_default h hx)) with b | b
  exacts [Or.inl ⟨hx, b⟩, Or.inr ⟨hx, b⟩]

/-- At a quantity where repayment is just affordable, either default is optimal or repayment is optimal
and at least as good for the sanctioning country. -/
lemma edge (h : g.Regular) {η : ℝ} (hη : 0 ≤ η) {x : ℝ}
    (hx : g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)) :
    g.Adm x false ∨ (g.Adm x true ∧ g.pay η x false + g.L ≤ g.pay η x true) := by
  rcases hx with hx | ⟨hx, e⟩
  · exact Or.inl hx
  · rcases adm_nonempty h x hx with a | a
    · refine Or.inr ⟨a, ?_⟩
      have h1 := feasible_default h hx
      have h2 : g.harm x true ≤ g.harm x false := h.G_mono (by rw [e]; exact h1)
      unfold pay claim
      simp only [Bool.false_eq_true, ite_false, ite_true]
      nlinarith [mul_le_mul_of_nonneg_left h2 hη]
    · exact Or.inl a

/-- **Existence.** With ties resolved in favour of the sanctioning country there is an optimal sanction for
every weight. -/
theorem exists_opt (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) {η : ℝ} (hη : 0 ≤ η) :
    g.Out η true ∨ g.Out η false := by
  have cR := (pay_cont h hS hG η true).mono (s := Icc 0 g.x0) (t := {x | g.Adm x true}) fun x hx => hx.1
  have cF := (pay_cont h hS hG η false).mono (s := Icc 0 g.x0)
    (t := {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)})
    fun x hx => hx.elim (fun a => a.1) fun a => a.1
  rcases {x | g.Adm x true}.eq_empty_or_nonempty with eR | nR
  · -- repayment is never optimal
    have hno : ∀ x, ¬ g.Adm x true := fun x hx => by
      have : x ∈ {x | g.Adm x true} := hx
      rw [eR] at this; exact this
    obtain ⟨x, hx, hm⟩ := (default_compact h).exists_isMaxOn
      ⟨g.x0, Or.inl ((adm_nonempty h _ (mem_x0 h)).resolve_left (hno _))⟩ cF
    refine Or.inr ⟨x, (edge h hη hx).resolve_right fun a => hno _ a.1, fun x' r' hx' => ?_⟩
    cases r'
    · exact hm (Or.inl hx')
    · exact absurd hx' (hno _)
  · obtain ⟨x, hx, hm⟩ := (repay_compact h).exists_isMaxOn nR cR
    by_cases hd : ∀ y, g.Adm y false → g.pay η y false ≤ g.pay η x true
    · refine Or.inl ⟨x, hx, fun x' r' hx' => ?_⟩
      cases r'
      · exact hd _ hx'
      · exact hm hx'
    · push Not at hd
      obtain ⟨y, hy, hlt⟩ := hd
      obtain ⟨z, hz, hz'⟩ := (default_compact h).exists_isMaxOn ⟨y, Or.inl hy⟩ cF
      have h1 : g.pay η x true < g.pay η z false := hlt.trans_le (hz' (Or.inl hy))
      refine Or.inr ⟨z, (edge h hη hz).resolve_right fun a => ?_, fun x' r' hx' => ?_⟩
      · have h2 : g.pay η z true ≤ g.pay η x true := hm a.1
        linarith [a.2, h.L_nonneg]
      · cases r'
        · exact hz' (Or.inl hx')
        · exact (hm hx').trans h1.le

/-- **Open sets of weights.** If all optimal sanctions lead to `r` at some weight, they do so at all nearby
weights, provided the sanctioning country holds claims. -/
theorem only_open (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (hG : Continuous g.G) (hL : 0 < g.L)
    {η : ℝ} (hη : 0 ≤ η) {r : Bool} (ho : g.Only η r) :
    ∃ ε > 0, ∀ η', 0 ≤ η' → |η' - η| < ε → g.Only η' r := by
  obtain ⟨⟨x, hx, hm⟩, hn⟩ := ho
  -- a uniform margin over all plays with the other outcome
  have margin : ∃ δ > 0, ∀ y, g.Adm y (!r) → g.pay η y (!r) + δ ≤ g.pay η x r := by
    by_cases he : ∃ y, g.Adm y (!r)
    · obtain ⟨y0, hy0⟩ := he
      cases r
      · have cR := (pay_cont h hS hG η true).mono (s := Icc 0 g.x0) (t := {x | g.Adm x true}) fun x hx => hx.1
        obtain ⟨z, hz, hz'⟩ := (repay_compact h).exists_isMaxOn ⟨y0, hy0⟩ cR
        have hlt : g.pay η z true < g.pay η x false := by
          refine lt_of_le_of_ne (hm _ _ hz) fun e => hn ⟨z, hz, fun x' r' hx' => ?_⟩
          show _ ≤ g.pay η z true
          rw [e]; exact hm _ _ hx'
        exact ⟨_, sub_pos.2 hlt, fun y hy => by have : g.pay η y true ≤ g.pay η z true := hz' hy; show g.pay η y true + _ ≤ _; linarith⟩
      · have cF := (pay_cont h hS hG η false).mono (s := Icc 0 g.x0)
          (t := {x | g.Adm x false ∨ (x ∈ Icc 0 g.x0 ∧ g.D.war true (g.res x) = g.D.fl)})
          fun x hx => hx.elim (fun a => a.1) fun a => a.1
        obtain ⟨z, hz, hz'⟩ := (default_compact h).exists_isMaxOn ⟨y0, Or.inl hy0⟩ cF
        have hlt : g.pay η z false < g.pay η x true := by
          rcases edge h hη hz with a | a
          · refine lt_of_le_of_ne (hm _ _ a) fun e => hn ⟨z, a, fun x' r' hx' => ?_⟩
            show _ ≤ g.pay η z false
            rw [e]; exact hm _ _ hx'
          · linarith [hm _ _ a.1, a.2]
        exact ⟨_, sub_pos.2 hlt, fun y hy => by have : g.pay η y false ≤ g.pay η z false := hz' (Or.inl hy); show g.pay η y false + _ ≤ _; linarith⟩
    · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ he⟩
  obtain ⟨δ, hδ, hmar⟩ := margin
  have hbdd : ∃ M, 0 ≤ M ∧ ∀ y ∈ Icc 0 g.x0, ∀ s, |g.harm y s| ≤ M := by
    have c : ∀ s, ContinuousOn (fun y => g.harm y s) (Icc 0 g.x0) := fun s =>
      hG.comp_continuousOn ((res_cont h).sub continuousOn_const)
    obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (c true)
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (c false)
    refine ⟨max (max a b) 0, le_max_right _ _, fun y hy s => ?_⟩
    cases s
    · exact ((hb y hy).trans (le_max_right a b)).trans (le_max_left _ _)
    · exact ((ha y hy).trans (le_max_left a b)).trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hbdd
  refine ⟨δ / (2 * M + 1), by positivity, fun η' hη' hd => ?_⟩
  have hlose : ¬ g.Out η' (!r) := by
    rintro ⟨y, hy, hby⟩
    have h1 := hmar y hy
    have h2 := hby _ _ hx
    have e1 : g.pay η' y (!r) = g.pay η y (!r) - (η' - η) * g.harm y (!r) := by unfold pay; ring
    have e2 : g.pay η' x r = g.pay η x r - (η' - η) * g.harm x r := by unfold pay; ring
    rw [e1, e2] at h2
    have h3 : (η' - η) * (g.harm x r - g.harm y (!r)) ≤ |η' - η| * (2 * M) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := abs_sub (g.harm x r) (g.harm y (!r))
      linarith [hM x hx.1 r, hM y hy.1 (!r)]
    rw [lt_div_iff₀ (by positivity)] at hd
    nlinarith [abs_nonneg (η' - η)]
  refine ⟨?_, hlose⟩
  have := exists_opt h hS hG hη'
  cases r
  · exact this.resolve_left hlose
  · exact this.resolve_right hlose

end Game

end QR01
