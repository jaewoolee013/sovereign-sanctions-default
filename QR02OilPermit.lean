import QR02OilAccounts

/-!
An explicit competitive export permit market. Given the license price, traders
choose any nonnegative quantity. Unsold permits have price zero. The compact
quota-constrained optimization in Equilibrium is precisely its projection.
-/
noncomputable section
namespace QR02.Oil

def Permit (p P q x ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ x ≤ q ∧ ℓ*(q-x) = 0 ∧ MaxNonneg (fun v => (P-p-ℓ)*v) x

lemma permit_conditions {p P q x ℓ : ℝ} (h : Permit p P q x ℓ) :
    P-p ≤ ℓ ∧ (P-p-ℓ)*x = 0 := by
  obtain ⟨_,_,_,hx,ho⟩ := h
  have hl : P-p-ℓ ≤ 0 := by linarith [ho (x+1) (by linarith)]
  exact ⟨by linarith,le_antisymm (mul_nonpos_of_nonpos_of_nonneg hl hx)
    (by simpa only [mul_zero] using ho 0 le_rfl)⟩

theorem permit_revenue {p P q x ℓ : ℝ} (h : Permit p P q x ℓ) :
    ℓ*x = (P-p)*x := by linarith [(permit_conditions h).2]

theorem permit_iff {p P q x : ℝ} : Arbitrage p P q x ↔ ∃ ℓ, Permit p P q x ℓ := by
  constructor
  · rintro ⟨hx,hq,ho⟩
    rcases le_total p P with h|h
    · refine ⟨P-p,sub_nonneg.mpr h,hq,?_,hx,?_⟩
      · have h1 := ho q (hx.trans hq) le_rfl
        have h2 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq)
        linarith
      · intro v _
        simp
    · refine ⟨0,le_rfl,hq,zero_mul _,hx,?_⟩
      intro v hv
      have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hv
      linarith [ho 0 le_rfl (hx.trans hq)]
  · rintro ⟨ℓ,h⟩
    obtain ⟨_,hz⟩ := permit_conditions h
    obtain ⟨hl,hq,hb,hx,ho⟩ := h
    refine ⟨hx,hq,?_⟩
    intro v hv hvq
    linarith only [ho v hv,hb,mul_le_mul_of_nonneg_left hvq hl]

theorem permit_at_zero {p P ℓ : ℝ} :
    Permit p P 0 0 ℓ ↔ max 0 (P-p) ≤ ℓ := by
  constructor
  · intro h
    exact max_le h.1 (permit_conditions h).1
  · intro h
    obtain ⟨hl,hm⟩ := max_le_iff.mp h
    refine ⟨hl,le_rfl,by simp,le_rfl,?_⟩
    intro v hv
    simp only [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hv

theorem permit_unique {p P q x ℓ ℓ' : ℝ} (hq : 0 < q)
    (h : Permit p P q x ℓ) (h' : Permit p P q x ℓ') : ℓ = ℓ' := by
  have h1 := permit_revenue h
  have h2 := permit_revenue h'
  apply mul_right_cancel₀ hq.ne'
  linarith only [h1,h2,h.2.2.1,h'.2.2.1]

variable (w : QR02.Oil)

/-- At an embargo, the supporting permit price is not unique even though
    each allocation, the realized oil prices, and all accounts are unique. -/
theorem embargo_permits :
    w.Equilibrium 0 (w.alloc 0) ∧
      ∀ ℓ : ℝ, Permit (w.alloc 0).p (w.alloc 0).P 0 0 ℓ ↔ w.A-w.d ≤ ℓ := by
  refine ⟨w.alloc_equilibrium le_rfl w.xf_pos.le le_rfl (.inl rfl),fun ℓ => ?_⟩
  rw [permit_at_zero]
  simp only [alloc,price,localPrice,zero_div,sub_zero,add_zero,max_eq_right (sub_nonneg.mpr w.hA.le)]

theorem permit_account {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) :
    (∃ ℓ, Permit t.p t.P q t.x ℓ) ∧
    ∀ ℓ, Permit t.p t.P q t.x ℓ →
      producer t + ℓ*t.x - profit w.d w.d = w.revenue t.x := by
  refine ⟨permit_iff.mp h.exportOpt,fun ℓ hl => ?_⟩
  rw [permit_revenue hl]
  exact (w.accounts h).1

end QR02.Oil
