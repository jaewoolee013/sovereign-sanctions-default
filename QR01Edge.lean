import QR01Pivot

/-!
# Q-R01, the boundary cases of the classification

The remaining knife-edge: the debtor passes the embargo test, but only just. Then the weights at which the
costly decision is optimal still form an upper interval, or it is never optimal. Together with
`free_repay` and `free_other` this covers every economy with `κ ≠ φ0`; the case `κ = φ0` is trivial.
-/

open Set

namespace QR01

namespace Game

variable {g : Game}

/-- **Passing the embargo test, strictly or not:** the costly decision is never an optimal outcome, or it is
optimal exactly from some weight on. -/
theorem pass_upper (h : g.Sharp) {r : Bool} (hr : g.D.now (!r) < g.D.now r) (h0 : ¬ g.D.Best r (g.res g.x0)) (hE : g.Test r) :
    (∀ η, 0 ≤ η → g.Only η (!r)) ∨ ∃ a, 0 ≤ a ∧ ∀ η, 0 ≤ η → (g.Out η r ↔ a ≤ η) := by
  by_cases he : ∃ x, g.Adm x r
  swap
  · exact Or.inl fun η hη => never h (fun x hx => he ⟨x, hx⟩) hη
  obtain ⟨xh, hp⟩ := exists_pivot h.reg hr h0 he
  have hle := (test_iff h.reg hr h0 hp).1 hE
  obtain ⟨-, hcl⟩ := costly_interval h hr h0 hp
  by_cases ho : ∃ η, 0 ≤ η ∧ g.Out η r
  swap
  · exact Or.inl fun η hη => other_exists h hη fun H => ho ⟨η, hη, H⟩
  right
  obtain ⟨A, hA⟩ : ∃ A, A = {η | 0 ≤ η ∧ g.Out η r} := ⟨_, rfl⟩
  rw [← hA] at hcl
  have mem : ∀ {η}, η ∈ A ↔ 0 ≤ η ∧ g.Out η r := by intro η; rw [hA]; rfl
  have ne : A.Nonempty := by obtain ⟨η, H⟩ := ho; exact ⟨η, mem.2 H⟩
  have bd : BddBelow A := ⟨0, fun η hη => (mem.1 hη).1⟩
  refine ⟨sInf A, le_csInf ne fun η hη => (mem.1 hη).1, fun η hη => ⟨fun H => csInf_le bd (mem.2 ⟨hη, H⟩), fun hle' => ?_⟩⟩
  have hin := hcl.csInf_mem ne bd
  have hout := (out_iff_pivot h.reg hp (mem.1 hin).1).1 (mem.1 hin).2
  refine (out_iff_pivot h.reg hp hη).2 fun x hx => ?_
  -- every other outcome does at least as much damage as the pivot
  have hh : g.harm xh r ≤ g.harm x (!r) := by
    refine (h.reg.G_mono ?_).trans (harm_low h (!r) hx.1)
    unfold Debtor.war
    rw [res_zero h]; linarith
  have := hout x hx
  unfold pay at this ⊢
  nlinarith [mul_le_mul_of_nonneg_right hle' (sub_nonneg.2 hh)]

/-- Equal date 0 costs: the policy is irrelevant for the decision of the debtor, and the outcome is the same
at all weights. -/
theorem equal_costs (h : g.Regular) (hκ : g.D.κ = g.D.φ0) (r : Bool) {η η' : ℝ} : g.Only η r → ¬ g.Only η' (!r) := by
  have hn : ∀ s, g.D.now s = g.D.φ0 := by intro s; cases s <;> simp [Debtor.now, hκ]
  have fe : ∀ x ∈ Icc 0 g.x0, ∀ s, g.D.Feasible s (g.res x) := by
    intro x hx s
    have := feasible_default h hx
    unfold Debtor.Feasible Debtor.war at this ⊢
    rw [hn] at this ⊢; exact this
  have ind : ∀ {x x'}, x ∈ Icc 0 g.x0 → x' ∈ Icc 0 g.x0 → ∀ s, g.D.Best s (g.res x) → g.D.Best s (g.res x') := by
    intro x x' hx hx' s hs
    refine ⟨fe x' hx' s, fun _ => ?_⟩
    have := hs.2 (fe x hx (!s))
    unfold Debtor.value Debtor.war at this ⊢
    rw [hn, hn] at this ⊢
    linarith
  rintro ⟨⟨x1, a1, b1⟩, n1⟩ ⟨⟨x2, a2, b2⟩, n2⟩
  rw [Bool.not_not] at n2
  -- both decisions are optimal at all quantities; the damage is the same, so claims decide
  have hh : ∀ x s s', g.harm x s = g.harm x s' := by intro x s s'; unfold harm Debtor.war; rw [hn, hn]
  have c1 : g.claim (!r) ≤ g.claim r := by
    have := b1 x1 (!r) ⟨a1.1, ind a2.1 a1.1 _ a2.2⟩
    unfold pay at this
    rw [hh x1 (!r) r] at this
    linarith
  refine n2 ⟨x2, ⟨a2.1, ind a1.1 a2.1 _ a1.2⟩, fun x' r' hx' => (b2 x' r' hx').trans ?_⟩
  unfold pay
  rw [hh x2 (!r) r]
  linarith

end Game

end QR01
