import QR02ExistCounter

/-! An infinite interlacing of intervals with and without optimizers, in a single
market with globally strictly increasing (discontinuous) damage. -/
noncomputable section
open Set QR01 QR01.Lin QR02.Examples
namespace QR02.Islands

def q (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma qp (n : ℕ) : 0 < q n := by unfold q; positivity

lemma qstep (n : ℕ) : q (n+1) = q n/2 := by
  unfold q
  rw [pow_succ]
  ring

lemma qanti : StrictAnti q :=
  strictAnti_nat_of_succ_lt fun n => by rw [qstep]; linarith [qp n]

lemma ql (n : ℕ) : q n ≤ 1 := by
  simpa [q] using qanti.antitone (Nat.zero_le n)

def cash (x : ℝ) : ℝ := 1+x*(8-x)
lemma cash_strict : StrictMonoOn cash (Icc 0 3) := by
  intro x hx y hy h
  unfold cash
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith [hx.2,hy.2] : 0 < 8-y-x)]

def steps (w : ℝ) : Set ℝ := insert 0 {z | ∃ n, cash (q n) ≤ w ∧ z = 5*(q n)^2/2}
lemma zero_steps (w : ℝ) : 0 ∈ steps w := mem_insert _ _
lemma bdd_steps (w : ℝ) : BddAbove (steps w) := by
  refine ⟨5/2, ?_⟩
  rintro z (e|⟨n,_,rfl⟩)
  · rw [e]; norm_num
  · nlinarith [qp n, ql n]

lemma floor_mono : Monotone (fun w => sSup (steps w)) := by
  intro v w hvw
  refine csSup_le ⟨0,zero_steps v⟩ (fun z hz => le_csSup (bdd_steps w) ?_)
  rcases hz with e|⟨n,hn,hz⟩
  · exact Or.inl e
  · exact Or.inr ⟨n,hn.trans hvw,hz⟩

def coord (w : ℝ) := max 0 (4-Real.sqrt (17-w))
lemma coord_mono : Monotone coord := by
  intro v w hvw
  exact max_le_max le_rfl (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left hvw 17)) 4)

lemma coord_cash {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : coord (cash x) = x := by
  unfold coord cash
  rw [show 17-(1+x*(8-x)) = (4-x)^2 by ring, Real.sqrt_sq (by linarith [hx.2])]
  rw [sub_sub_cancel,max_eq_right hx.1]

def G (w : ℝ) := w + max (2*(coord w)^2) (sSup (steps w))

theorem strict : StrictMono G := by
  intro v w hvw
  have ha := coord_mono hvw.le
  have hp : 0 ≤ coord v := le_max_left _ _
  exact add_lt_add_of_lt_of_le hvw
    (max_le_max (by nlinarith : 2*coord v^2 ≤ 2*coord w^2) (floor_mono hvw.le))

def base (x : ℝ) := 1+8*x+x^2

theorem ge_base {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) : base x ≤ G (cash x) := by
  unfold G
  rw [coord_cash hx]
  apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
  unfold base cash
  exact le_of_eq (by ring)

theorem jump_floor {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (n : ℕ) (hn : q n ≤ x) :
    cash x + 5*(q n)^2/2 ≤ G (cash x) := by
  have hq : q n ∈ Icc (0:ℝ) 3 := ⟨(qp n).le, by linarith [ql n]⟩
  have hm := cash_strict.monotoneOn hq hx hn
  exact add_le_add le_rfl (le_trans
    (le_csSup (bdd_steps (cash x)) (show 5*q n^2/2 ∈ steps (cash x) from Or.inr ⟨n,hm,rfl⟩))
    (le_max_right _ _))

lemma before_mem (n : ℕ) {x : ℝ} (hx : x ∈ Ico (3*q n/4) (q n)) :
    x ∈ Icc (0:ℝ) 3 := ⟨by linarith [qp n,hx.1], by linarith [ql n,hx.2]⟩

theorem before (n : ℕ) {x : ℝ} (hx : x ∈ Ico (3*q n/4) (q n)) :
    G (cash x) = base x := by
  have hi := before_mem n hx
  have hsup : sSup (steps (cash x)) ≤ 2*x^2 := by
    refine csSup_le ⟨0,zero_steps _⟩ ?_
    rintro z (e|⟨m,hm,rfl⟩)
    · rw [e]; positivity
    have hq : q m ∈ Icc (0:ℝ) 3 := ⟨(qp m).le, by linarith [ql m]⟩
    have hg := (cash_strict.le_iff_le hq hi).mp hm
    have hl : n < m := lt_of_not_ge fun h => not_lt.mpr (qanti.antitone h) (hg.trans_lt hx.2)
    have hs := qanti.antitone (show n+1 ≤ m from hl)
    rw [qstep] at hs
    have ht : 3*q m ≤ 2*x := by linarith [hx.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith [qp m] : 0 ≤ 2*x+3*q m),sq_nonneg (q m)]
  unfold G
  rw [coord_cash hi,max_eq_left hsup]
  unfold cash base
  ring

end QR02.Islands
