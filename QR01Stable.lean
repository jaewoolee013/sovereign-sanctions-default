import QR01Nearby
import QR01Main

/-!
# Q-R01, any finite number of changes on an open set of debtors

The economy of `endless_changes` sits on a coincidence: the debtor is indifferent exactly at oil revenue `φ0 - κ`. Every finite number of its changes survives small changes of
all numbers that describe the debtor and the claims, so for every `n` there are economies without the coincidence, on either side of it, in which the outcome changes `n` times. Their outcome is constant
for large weights by `World.ends_of_the_scale`.
-/

open Set Filter Topology

namespace QR01

lemma later1_cont {c : ℝ} (hc : 1 / 2 < c) : ContinuousAt later1 c := by
  have h0 : c ≠ 0 := by linarith
  have : ContinuousAt crra2 c := (continuousAt_inv₀ h0).neg
  exact this.congr (by filter_upwards [lt_mem_nhds hc] with x hx; exact (ite_eq_left hx.le).symm)

lemma endless_slack (a : ℝ) : (endless a).Slack where
  repay := by norm_num [endless, endlessDebtor]
  default := by norm_num [endless, endlessDebtor]
  V_repay := later1_cont (by norm_num [endless, endlessDebtor])
  V_default := later1_cont (by norm_num [endless, endlessDebtor])

lemma endless_strict {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : (endless a).Strict :=
  ⟨strictMono_id, continuous_id, (endless_facts ha ha1).2.2.2.1⟩

namespace World

/-- A debtor that strictly prefers one decision without sanctions still does after small changes. -/
lemma free_nearby {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf) (hl : W.Slack) {r : Bool} (h0 : ¬ W.Free pf xf r) :
    ∀ᶠ n in 𝓝 W.numbers, ¬ (W.tune n).Free pf xf r := by
  have hx := xf_mem h
  have line : Tendsto (fun s : Numbers => (s, xf)) (𝓝 W.numbers) (𝓝[univ ×ˢ Icc 0 xf] (W.numbers, xf)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left xf).tendsto W.numbers, Eventually.of_forall fun s => ⟨mem_univ _, hx⟩⟩
  have e : ∀ n, (game (W.tune n) xf).res xf = (W.tune n).D.y0 + (pf * xf - (W.tune n).C xf) := by
    intro n
    show (W.tune n).D.y0 + (W.price xf * xf - W.C xf) = _
    rw [price_free h]; rfl
  have fb : ∀ r', W.D.Feasible r' ((game W xf).res xf) := fun r' => (value_tendsto h hl r' hx).2.self_of_nhdsWithin ⟨mem_univ _, hx⟩
  have hlt : W.D.value r ((game W xf).res xf) < W.D.value (!r) ((game W xf).res xf) := by
    by_contra hc
    refine h0 ?_
    unfold Free
    rw [← show (game W xf).res xf = W.D.y0 + (pf * xf - W.C xf) from e W.numbers]
    exact ⟨fb r, fun _ => not_lt.1 hc⟩
  have k := line.eventually (((value_tendsto h hl r hx).1.eventually_lt (value_tendsto h hl (!r) hx).1 hlt).and (value_tendsto h hl (!r) hx).2)
  filter_upwards [k] with n ⟨h1, h2⟩ h3
  unfold Free at h3
  rw [← e n] at h3
  exact absurd (h3.2 h2) (not_le.2 h1)

end World

/-- **Any finite number of changes on an open set of debtors.** For every `n`, every economy with numbers `(y0, y1, κ, B, φ0, φ1, β, α, βh)` close enough to those of `endless a` satisfies the standing
assumptions, its debtor defaults without sanctions, and its outcome changes `n` times, starting with either decision. -/
theorem endless_robust {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) : ∀ᶠ m in 𝓝 (endless a).numbers,
    ((endless a).tune m).Regular (3 - a) (dem (3 - a)) 1 ∧ ((endless a).tune m).Strict ∧ ¬ ((endless a).tune m).Free (3 - a) (dem (3 - a)) true ∧
      ∀ r, Changes ((endless a).tune m).Only n r := by
  obtain ⟨h, -, -, -, -, h4, -, h6⟩ := endless_facts ha ha1
  have hs := endless_strict ha ha1
  have hl := endless_slack a
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / a)
  have near : ∀ i ∈ Finset.range (n + 2), ∀ᶠ m in 𝓝 (endless a).numbers, ((endless a).tune m).Only ((i + 2 * N : ℕ) : ℝ) (if Even i then false else true) := by
    intro i _
    obtain ⟨c1, c2, c3⟩ := h6 (i + 2 * N) (hN.trans (Nat.cast_le.2 (by omega)))
    have ho : (endless a).Only ((i + 2 * N : ℕ) : ℝ) (if Even i then false else true) := by
      rcases Nat.even_or_odd i with e | e
      · rw [ite_eq_left e]; exact c1 (e.add (even_two_mul N))
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]; exact c2 (e.add_even (even_two_mul N))
    obtain ⟨q, p, x, z, hx⟩ := ho.1
    exact World.only_nearby h hs hl (Nat.cast_nonneg _) ho hx (c3 _ _ _ _ _ hx)
  filter_upwards [World.tune_regular h hs hl, World.free_nearby h hl h4, (Filter.eventually_all_finset _).2 near] with m ⟨m1, m2⟩ m3 m4
  refine ⟨m1, m2, m3, fun r => ?_⟩
  cases r
  · refine ⟨fun i => ((i + 2 * N : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega), Nat.cast_nonneg _, fun i hi => ?_⟩
    simpa using m4 i (Finset.mem_range.2 (by omega))
  · refine ⟨fun i => ((i + 1 + 2 * N : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega), Nat.cast_nonneg _, fun i hi => ?_⟩
    have := m4 (i + 1) (Finset.mem_range.2 (by omega))
    rcases Nat.even_or_odd i with e | e
    · rw [ite_eq_left e]
      rwa [ite_eq_right (Nat.not_even_iff_odd.2 e.add_one)] at this
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]
      rwa [ite_eq_left e.add_one] at this

/-- **Without the coincidence.** For every `n` and `ε > 0` there are an economy whose debtor strictly prefers repayment and one whose debtor strictly prefers default at oil revenue `φ0 - κ`, both with free revenue at
most `φ0 - κ + ε`, in which the outcome changes `n` times, starting with either decision. For all large weights the outcome is then repayment in the first and default in the second. -/
theorem many_changes_off_edge (n : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Bool) : ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧
    ¬ W.Free pf xf true ∧ pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε ∧ ¬ W.D.Best (!s) (W.D.y0 + (W.D.φ0 - W.D.κ)) ∧ (∀ r, Changes W.Only n r) ∧
    ∃ b, 0 ≤ b ∧ ∀ η, b < η → W.Only η s := by
  obtain ⟨a, ha, ha1, hae⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ^ 2 / 4 ≤ ε := by
    refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, ?_⟩
    have h1 : 0 < min 1 ε := lt_min one_pos hε
    nlinarith [min_le_left 1 ε, min_le_right 1 ε]
  obtain ⟨h, hκ, -⟩ := endless_facts ha ha1
  -- only the later cost of default is changed
  obtain ⟨path, hpath⟩ : ∃ path : ℝ → Numbers, path = fun t => (2, 2, 1, 1, 94 / 75, 9 / 28 + t, 1 / 2, 2 / 3, 1 / 2) := ⟨_, rfl⟩
  have p0 : path 0 = (endless a).numbers := by rw [hpath]; simp [World.numbers, endless, endlessDebtor]
  have hc : ContinuousAt path 0 := by rw [hpath]; fun_prop
  have ev := hc.eventually (by rw [p0]; exact endless_robust ha ha1 n)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℝ, |t| < δ ∧ |t| ≤ 1 / 10 ∧ (if s then 0 < t else t < 0) := by
    have hm : 0 < min (δ / 2) (1 / 10) := lt_min (by linarith) (by norm_num)
    have h1 := min_le_left (δ / 2) (1 / 10)
    have h2 := min_le_right (δ / 2) (1 / 10)
    cases s
    · exact ⟨-min (δ / 2) (1 / 10), by rw [abs_neg, abs_of_pos hm]; linarith, by rw [abs_neg, abs_of_pos hm]; exact h2, by simpa using hm⟩
    · exact ⟨min (δ / 2) (1 / 10), by rw [abs_of_pos hm]; linarith, by rw [abs_of_pos hm]; exact h2, by simpa using hm⟩
  obtain ⟨m1, m2, m3, m4⟩ := hball (y := t) (by rw [Real.dist_eq, sub_zero]; exact ht1)
  rw [abs_le] at ht2
  have hrev : (3 - a) * dem (3 - a) = 19 / 75 + a ^ 2 / 4 := by
    rw [dem_low (by linarith), show 4 - (3 - a) = 1 + a by ring, rev_high (by linarith)]
    have : (3 - a) ≠ 0 := by linarith
    field_simp; ring
  have hκ' : ((endless a).tune (path t)).D.κ < ((endless a).tune (path t)).D.φ0 := by
    rw [hpath]; show (1:ℝ) < 94 / 75; norm_num
  have hpref : ¬ ((endless a).tune (path t)).D.Best (!s)
      (((endless a).tune (path t)).D.y0 + (((endless a).tune (path t)).D.φ0 - ((endless a).tune (path t)).D.κ)) := by
    have e1 : later1 (2 - 1) = -1 := by unfold later1 crra2; norm_num
    have e2 : later1 (2 - (9 / 28 + t)) = -(2 - (9 / 28 + t))⁻¹ := ite_eq_left (by linarith)
    have vt : ((endless a).tune (path t)).D.value true (((endless a).tune (path t)).D.y0 + (((endless a).tune (path t)).D.φ0 - ((endless a).tune (path t)).D.κ)) = -(75 / 94) - 1 / 2 := by
      rw [hpath]
      show crra2 (2 + (94 / 75 - 1) - 1) + 1 / 2 * later1 (2 - 1) = _
      rw [e1]; unfold crra2; norm_num
    have vf : ((endless a).tune (path t)).D.value false (((endless a).tune (path t)).D.y0 + (((endless a).tune (path t)).D.φ0 - ((endless a).tune (path t)).D.κ)) =
        -1 - 1 / 2 * (2 - (9 / 28 + t))⁻¹ := by
      rw [hpath]
      show crra2 (2 + (94 / 75 - 1) - 94 / 75) + 1 / 2 * later1 (2 - (9 / 28 + t)) = _
      rw [e2]; unfold crra2; norm_num; ring
    have fe : ∀ r, ((endless a).tune (path t)).D.Feasible r (((endless a).tune (path t)).D.y0 + (((endless a).tune (path t)).D.φ0 - ((endless a).tune (path t)).D.κ)) := by
      intro r; rw [hpath]
      cases r
      · show (1:ℝ) / 2 ≤ 2 + (94 / 75 - 1) - 94 / 75; norm_num
      · show (1:ℝ) / 2 ≤ 2 + (94 / 75 - 1) - 1; norm_num
    have pos : 0 < 2 - (9 / 28 + t) := by linarith
    intro hB
    cases s
    · have k := hB.2 (fe _)
      simp only [Bool.not_false, Bool.not_true] at k
      simp only [Bool.false_eq_true, ite_false] at ht3
      rw [vt, vf] at k
      have : (2 - (9 / 28 + t))⁻¹ < (47 / 28)⁻¹ := (inv_lt_inv₀ pos (by norm_num)).2 (by linarith)
      norm_num at this; linarith
    · have k := hB.2 (fe _)
      simp only [Bool.not_false, Bool.not_true] at k
      simp only [ite_true] at ht3
      rw [vt, vf] at k
      have : (47 / 28 : ℝ)⁻¹ < (2 - (9 / 28 + t))⁻¹ := (inv_lt_inv₀ (by norm_num) pos).2 (by linarith)
      norm_num at this; linarith
  refine ⟨_, _, _, _, m1, m2, hκ', m3, ?_, hpref, m4, ?_⟩
  · rw [hpath]
    show (3 - a) * dem (3 - a) - 0 ≤ 94 / 75 - 1 + ε
    rw [hrev]; linarith
  · obtain ⟨b1, b2, -⟩ := World.ends_of_the_scale m1 m2 hκ' m3
    cases s
    · exact b2 (by simpa using hpref)
    · exact b1 (by simpa using hpref)

end QR01
