import QR01Closed
/- Audit example. Changing only rh changes y1 by half that amount,
   leaving preferences, oil, debt and all costs fixed. -/
open QR01
namespace Review
noncomputable def T (e : ℝ) : Lin := ⟨4, 3, 1/4, 2, 1/4, 4+e, 1, 1/8, 1/11⟩
lemma tOk {e : ℝ} (h : 0 ≤ e) : (T e).Ok := by
  constructor <;> norm_num [T] <;> linarith
theorem tangent : Changes (T 0).world.Only 2 false := by
  have h : Lin.Front (T 0) 2 := by
    refine ⟨tOk le_rfl, ?_, ?_, ?_, ?_⟩ <;> norm_num [T]
  exact h.double_iff.mpr (by norm_num [T, Lin.gain, Lin.Worth])
theorem above {e : ℝ} (h : 0 < e) :
    (T e).world.Regular 1 3 1 ∧ (∀ q p x z, ¬ (T e).world.Play q p x z true) ∧
    ¬ Changes (T e).world.Only 2 false := by
  have bad : ∀ q p x z, ¬ (T e).world.Play q p x z true := by
    intro q p x z play
    have k := (Lin.play_iff (tOk h.le) play).2.1
    simp only [ite_true, T] at k
    nlinarith [sq_nonneg (x-2)]
  refine ⟨by have w := Lin.world_regular (tOk h.le); norm_num [T] at w ⊢; exact w, bad, ?_⟩
  rintro ⟨w, -, -, alt⟩
  have a := (alt 1 (by decide)).1
  rw [ite_eq_right (by decide)] at a
  obtain ⟨q,p,x,z,hx⟩ := a
  exact bad q p x z hx.1

theorem arbitrarilyClose (δ : ℝ) (h : 0 < δ) :
    Changes (T 0).world.Only 2 false ∧
    ∃ e, 0 < e ∧ e < δ ∧ (T e).world.Regular 1 3 1 ∧
     (T e).world.D.y1 = (T 0).world.D.y1 + e / 2 ∧
     ¬ Changes (T e).world.Only 2 false := by
  have hp : 0 < δ / 2 := by linarith
  exact ⟨tangent, δ/2, hp, by linarith, (above hp).1, by norm_num [T,Lin.world,Lin.debtor]; ring, (above hp).2.2⟩
#print axioms arbitrarilyClose
end Review
