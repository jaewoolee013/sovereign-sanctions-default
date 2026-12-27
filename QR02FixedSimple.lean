import QR02FixedExample

/-! The exact exceptional test reduces to two primitive equalities. -/
noncomputable section
open QR01
namespace QR02.Oil
namespace Lines
variable (p : Lines)

lemma exceptional_gap (h : p.δ = p.B) :
    p.Q p.z = p.a ∧ p.a < p.U := by
  have hz : p.Q p.z = p.a := by
    rw [p.right le_rfl,h]
    ring
  refine ⟨hz,lt_of_lt_of_le ?_ (le_max_right _ _)⟩
  rw [←hz,p.mid p.huz.le le_rfl,p.mid le_rfl p.huz.le]
  exact add_lt_add_right
    (mul_lt_mul_of_neg_left p.huz (sub_neg.mpr (h.trans_lt p.hJ))) _

end Lines
namespace Cut

variable {w : Oil} {D : Debtor} {b L : ℝ} (c : w.Cut D b)

include c in
/-- The new D-to-R reversal occurs exactly when the fiscal root equals
the cost gap and debt receipts equal the sanctioner's oil surplus at b. -/
theorem gain_simple_iff (hL : 0 ≤ L) :
    Changes (w.only D id L true) 1 false ∧ ¬ Changes (w.only D id L false) 1 false ↔
      D.φ0-D.κ = w.revenue b ∧ L = w.surplus b := by
  rw [c.fixed_priority_gain hL]
  change _ ↔ c.lines.δ = c.lines.B ∧ L = c.lines.a
  constructor
  · rintro ⟨h,k,_⟩
    exact ⟨h,k.symm.trans (c.lines.exceptional_gap h).1⟩
  · rintro ⟨h,k⟩
    obtain ⟨hf,hu⟩ := c.lines.exceptional_gap h
    exact ⟨h,hf.trans k.symm,k.trans_lt hu⟩

end Cut
end QR02.Oil
