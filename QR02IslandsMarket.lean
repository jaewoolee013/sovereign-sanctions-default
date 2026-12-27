import QR02Islands

/-! Positive-length families of optimizer existence and nonexistence. -/
noncomputable section
open Set QR01 QR01.Lin QR02.Examples
namespace QR02.Islands

abbrev market := alter jumpLin G
abbrev game := side jumpLin G

theorem regular : market.Regular 5 3 1 ∧ market.claims = 1 ∧ market.D.φ0 < market.D.κ := by
  refine ⟨?_,?_,?_⟩
  · have hr := alter_regular jump_ok strict.monotone
    norm_num [market,jumpLin] at hr ⊢
    exact hr
  · norm_num [market,World.claims,alter,Lin.world,Lin.debtor,jumpLin]
  · norm_num [market,alter,Lin.world,Lin.debtor,jumpLin]

theorem all_repay {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : game.AdmT x true := by
  refine ⟨hx,(side_best jump_ok strict.monotone (x := x) hx true).mpr ?_⟩
  norm_num [jumpLin]
  nlinarith [hx.1,hx.2]

def weight (t : ℝ) := 1/(8+2*t)

def score (t x : ℝ) := (8+2*t)*(2+x)-G (cash x)
def ideal (t x : ℝ) := (8+2*t)*(2+x)-base x

theorem scaled {x t : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 3) :
    (8+2*t)*game.pay (weight t) x true = score t x := by
  rw [side_pay jump_ok strict.monotone hx]
  norm_num [jumpLin]
  rw [show 2+x*(8-x)-1 = 1+x*(8-x) by ring]
  unfold score cash weight
  have hz : 8+2*t ≠ 0 := by linarith
  field_simp
  ring

lemma identity (t x : ℝ) : ideal t x = ideal t t - (x-t)^2 := by
  unfold ideal base
  ring

lemma below {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (t : ℝ) : score t x ≤ ideal t x :=
  sub_le_sub_left (ge_base hx) _

lemma expose (n : ℕ) {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 3)
    (ht : t ∈ Icc (q n) (33*q n/32)) : score t x < ideal t (q n) := by
  rcases lt_or_ge x (q n) with h|h
  · refine (below hx t).trans_lt ?_
    rw [identity t x,identity t (q n)]
    nlinarith [mul_pos (sub_pos.mpr h)
      (by linarith [ht.1] : 0 < 2*t-x-q n)]
  rcases lt_or_ge (11*q n/10) x with k|k
  · refine (below hx t).trans_lt ?_
    rw [identity t x,identity t (q n)]
    nlinarith [mul_pos (by linarith [qp n] : 0 < x-q n)
      (by linarith [qp n,ht.2] : 0 < x+q n-2*t)]
  have gap : score t x ≤ ideal t x - (q n)^2/20 := by
    have hj := jump_floor hx n h
    unfold score ideal base
    unfold cash at hj ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr k)
      (by linarith [qp n,hx.1] : 0 ≤ 11*q n/10+x),sq_nonneg (q n)]
  refine gap.trans_lt ?_
  rw [identity t x,identity t (q n)]
  nlinarith [sq_pos_of_pos (qp n),sq_nonneg (x-t),
    mul_nonneg (sub_nonneg.mpr ht.2)
      (by linarith [qp n,ht.1] : 0 ≤ t-q n+q n/32)]

theorem missed (n : ℕ) {t : ℝ} (ht : t ∈ Icc (q n) (33*q n/32)) :
    weight t ∈ market.MissingT := by
  have hp := (qp n).trans_le ht.1
  have he : 0 ≤ weight t := by unfold weight; positivity
  rw [World.missingT_reduce regular.1]
  change 0 ≤ weight t ∧ ¬game.ExistsT (weight t)
  refine ⟨he,?_⟩
  rintro ⟨r,x,hx⟩
  have hi : x ∈ Icc (0:ℝ) 3 := hx.1.1
  have er := game.admT_single hx.1 (all_repay hi)
  subst r
  have hsup : ∀ y ∈ Ico (3*q n/4) (q n), ideal t y ≤ score t x := by
    intro y hy
    have hj := before_mem n hy
    have hh := mul_le_mul_of_nonneg_left (hx.2 y true (all_repay hj))
      (by linarith : 0 ≤ 8+2*t)
    rw [scaled hp hj,scaled hp hi,score,before n hy] at hh
    exact hh
  have upper := Existence.onClosure (f := ideal t) (by unfold ideal base; fun_prop) hsup (q n)
    (by rw [closure_Ico (by linarith [qp n] : 3*q n/4 ≠ q n)]
        exact ⟨by linarith [qp n],le_rfl⟩)
  exact not_lt.mpr upper (expose n hi ht)

theorem attained (n : ℕ) {t : ℝ} (ht : t ∈ Ico (3*q n/4) (q n)) :
    ∃ r q' p x z, market.OptT (weight t) q' p x z r := by
  have hp : 0 < t := by linarith [qp n,ht.1]
  have hi := before_mem n ht
  rw [World.existsT_iff regular.1]
  change game.ExistsT (weight t)
  refine ⟨true,t,all_repay hi,fun y r hy => ?_⟩
  have hj : y ∈ Icc (0:ℝ) 3 := hy.1
  have er := game.admT_single hy (all_repay hj)
  subst r
  apply le_of_mul_le_mul_left _ (show 0 < 8+2*t by linarith)
  rw [scaled hp hj,scaled hp hi]
  conv_rhs => rw [score,before n ht]
  refine (below hj t).trans ?_
  rw [identity t y]
  exact sub_le_self _ (sq_nonneg _)

theorem jumps : ¬Continuous G := by
  intro hc
  have h := missed 0 (t:=q 0) ⟨le_rfl,by linarith [qp 0]⟩
  exact h.2 (World.existsT_front regular.1 hc regular.2.2.le h.1)

end QR02.Islands
