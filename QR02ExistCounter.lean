import QR02ExistExamples
import QR02ExistJump

/-! Weakly increasing discontinuous damage. A disconnected set of missing optima,
    with positive claims and repayment at every quantity. -/

open Set QR01 QR01.Lin
namespace QR02.Examples

noncomputable def jump (w : ℝ) : ℝ :=
  if w < 8 then 0 else if w ≤ 13 then 1 else if w < 16 then 3 else 4

lemma jump_mono : Monotone jump := by
  intro x y hxy
  unfold jump
  split_ifs <;> linarith

noncomputable def jumpLin : Lin := ⟨8,3,1,1,2,0,2,1/2,1/3⟩
noncomputable abbrev jumpW := alter jumpLin jump
noncomputable abbrev jumpT := side jumpLin jump

lemma jump_ok : jumpLin.Ok := by constructor <;> norm_num [jumpLin]

theorem jump_reg : jumpW.Regular 5 3 1 ∧ jumpW.claims = 1 ∧ jumpW.D.φ0 < jumpW.D.κ := by
  refine ⟨?_,?_,?_⟩
  · have hr := alter_regular jump_ok jump_mono
    norm_num [jumpW,jumpLin] at hr ⊢
    exact hr
  · norm_num [jumpW,World.claims,alter,Lin.world,Lin.debtor,jumpLin]
  · norm_num [jumpW,alter,Lin.world,Lin.debtor,jumpLin]

lemma jump_R {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : jumpT.AdmT x true := by
  refine ⟨hx,(side_best jump_ok jump_mono (x := x) hx true).mpr ?_⟩
  norm_num [jumpLin]
  nlinarith [hx.1,hx.2]

lemma jump_pay {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (η : ℝ) :
    jumpT.pay η x true =
      2+x-η*(if x < 1 then 0 else if x ≤ 2 then 1 else if x < 3 then 3 else 4) := by
  have hg : ∀ y ∈ Icc (0:ℝ) 3, y < x → 1+y*(8-y) < 1+x*(8-x) := by
    intro y hy hyx
    nlinarith [mul_pos (sub_pos.mpr hyx) (by linarith [hx.2,hy.2] : 0 < 8-x-y)]
  have hl : ∀ y ∈ Icc (0:ℝ) 3, x < y → 1+x*(8-x) < 1+y*(8-y) := by
    intro y hy hxy
    nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith [hx.2,hy.2] : 0 < 8-x-y)]
  have h1 : 1+x*(8-x) < 8 ↔ x < 1 := by
    constructor
    · intro h; by_contra hn
      rcases (not_lt.mp hn).eq_or_lt with e | e
      · subst x; norm_num at h
      · linarith [hg 1 (by norm_num) e]
    · intro h; linarith [hl 1 (by norm_num) h]
  have h2 : 1+x*(8-x) ≤ 13 ↔ x ≤ 2 := by
    constructor
    · intro h; by_contra hn; linarith [hg 2 (by norm_num) (not_le.mp hn)]
    · intro h; rcases h.eq_or_lt with e | e
      · subst x; norm_num
      · linarith [hl 2 (by norm_num) e]
  have h3 : 1+x*(8-x) < 16 ↔ x < 3 := by
    constructor
    · intro h; exact lt_of_le_of_ne hx.2 fun e => by subst x; norm_num at h
    · intro h; linarith [hl 3 (by norm_num) h]
  rw [side_pay jump_ok jump_mono hx]
  norm_num [jumpLin]
  rw [show 2+x*(8-x)-1 = 1+x*(8-x) by ring, jump]
  simp only [h1,h2,h3]
  split_ifs <;> ring

lemma jump_upper {x η : ℝ} (ho : jumpT.OptT η x true) :
    3 ≤ jumpT.pay η x true ∧ 5-3*η ≤ jumpT.pay η x true := by
  have h1 : ∀ y ∈ Ico (0:ℝ) 1, 2+y ≤ jumpT.pay η x true := by
    intro y hy
    have hi : y ∈ Icc (0:ℝ) 3 := ⟨hy.1,by linarith [hy.2]⟩
    have hh := ho.2 y true (jump_R hi)
    rw [jump_pay hi,ite_eq_left hy.2] at hh
    linarith
  have h3 : ∀ y ∈ Ioo (2:ℝ) 3, 2+y-η*3 ≤ jumpT.pay η x true := by
    intro y hy
    have hi : y ∈ Icc (0:ℝ) 3 := ⟨by linarith [hy.1],hy.2.le⟩
    have hh := ho.2 y true (jump_R hi)
    rw [jump_pay hi,ite_eq_right (by linarith [hy.1] : ¬y < 1),ite_eq_right hy.1.not_ge,
      ite_eq_left hy.2] at hh
    exact hh
  have ha := Existence.onClosure (f := fun y => 2+y) (by fun_prop) h1 1
    (by rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]; norm_num)
  have hb := Existence.onClosure (f := fun y => 2+y-η*3) (by fun_prop) h3 3
    (by rw [closure_Ioo (by norm_num : (2:ℝ) ≠ 3)]; norm_num)
  constructor <;> linarith

theorem jump_exists {η : ℝ} (he : 0 ≤ η) :
    jumpT.ExistsT η ↔ η = 0 ∨ η ∈ Icc (1/2:ℝ) 1 := by
  constructor
  · rintro ⟨r,x,ho⟩
    have hx : x ∈ Icc (0:ℝ) 3 := ho.1.1
    have er := jumpT.admT_single ho.1 (jump_R hx)
    subst r
    obtain ⟨h1,h3⟩ := jump_upper ho
    rw [jump_pay hx] at h1 h3
    split_ifs at h1 h3
    · linarith
    · right; constructor <;> linarith
    · linarith
    · left; linarith [hx.2]
  · rintro (rfl | ⟨h1,h2⟩)
    · exact Game.existsT_zero (World.game_regular jump_reg.1)
    · have hi : (2:ℝ) ∈ Icc 0 3 := by norm_num
      refine ⟨true,2,jump_R hi,fun y s hy => ?_⟩
      have hx : y ∈ Icc (0:ℝ) 3 := hy.1
      have er := jumpT.admT_single hy (jump_R hx)
      subst s
      rw [jump_pay hi,jump_pay hx]
      norm_num
      split_ifs <;> linarith [hx.2]

/-- Even for φ₀ < κ and positive claims the continuous-damage conclusions
    cannot be inferred from monotonicity alone. -/
theorem jump_exact : jumpW.MissingT = Ioo 0 (1/2) ∪ Ioi 1 := by
  rw [World.missingT_reduce jump_reg.1]
  ext η
  change 0 ≤ η ∧ ¬jumpT.ExistsT η ↔ (0 < η ∧ η < 1/2) ∨ 1 < η
  by_cases he : 0 ≤ η
  · rw [jump_exists he]
    simp only [mem_Icc]
    constructor
    · rintro ⟨_,hn⟩
      have hp := lt_of_le_of_ne he (fun e => hn (Or.inl e.symm))
      rcases lt_or_ge η (1/2) with h | h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr (lt_of_not_ge fun hu => hn (Or.inr ⟨h,hu⟩))
    · rintro (⟨h1,h2⟩ | h) <;> refine ⟨he,?_⟩ <;> rintro (rfl | ⟨_,_⟩) <;> linarith
  · constructor
    · exact fun h => absurd h.1 he
    · rintro (⟨h1,h2⟩ | h) <;> linarith

theorem jump_not_cont : ¬Continuous jump := by
  intro hc
  have hh : (1/4:ℝ) ∈ jumpW.MissingT := by rw [jump_exact]; norm_num
  exact hh.2 (World.existsT_front jump_reg.1 hc jump_reg.2.2.le hh.1)

end QR02.Examples
