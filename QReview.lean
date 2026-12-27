import QR01Primitive
/- Independent addendum to Q-R01. No changes to QR01 imports. -/
open QR01
namespace Review
variable {g : Game}

/-- At a tie without sanctions all default alternatives are weakly dominated,
within the default branch, by unrestricted exports. -/
theorem freeDefault {η : ℝ} (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    (r0 : g.D.Best true (g.res g.x0)) (d0 : g.D.Best false (g.res g.x0))
    (hn : 0 ≤ η) (o : g.Out η false) : g.Opt η g.x0 false := by
  obtain ⟨x,hx,win⟩ := o
  have m : g.res g.x0 ≤ g.res x := by
    by_contra! hlt
    have hh : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hk
    exact (Debtor.best_strict h.debtor hh hx.2 hlt).2 r0
  have v : g.harm g.x0 false ≤ g.harm x false := by
    apply h.G_mono
    unfold Debtor.war
    linarith
  refine ⟨⟨Game.mem_x0 h,d0⟩, fun y t hy => (win y t hy).trans ?_⟩
  have hs := h.S_mono hx.1 (Game.mem_x0 h) hx.1.2
  unfold Game.pay
  linarith [mul_le_mul_of_nonneg_left v hn]

theorem atTie (h : g.Regular) (hk : g.D.κ < g.D.φ0)
    (r0 : g.D.Best true (g.res g.x0)) (d0 : g.D.Best false (g.res g.x0)) :
    ¬ Changes g.Only 2 false := by
  rintro ⟨η,hm,hn,hs⟩
  have a := (hs 0 (by decide)).1
  have b := hs 1 (by decide)
  have c := (hs 2 (by decide)).1
  rw [ite_eq_left (by decide)] at a c
  rw [ite_eq_right (by decide)] at b
  have lt := hm 0 1 (by decide) (by decide)
  have gt := hm 1 2 (by decide) (by decide)
  have u := freeDefault h hk r0 d0 hn a
  have v := freeDefault h hk r0 d0 (hn.trans (lt.trans gt).le) c
  apply b.2
  refine ⟨g.x0, u.1, ?_⟩
  intro y t hy
  have left := u.2 y t hy
  have right := v.2 y t hy
  change g.pay (η 1) y t ≤ g.pay (η 1) g.x0 false
  unfold Game.pay at left right ⊢
  rcases le_total (g.harm y t) (g.harm g.x0 false) with s|s
  · linarith [mul_le_mul_of_nonneg_left s (sub_nonneg.mpr gt.le)]
  · linarith [mul_le_mul_of_nonneg_left s (sub_nonneg.mpr lt.le)]

/-- Weak willingness to repay suffices, even if default is also best. -/
theorem weakRepay {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
    (hk : W.D.κ < W.D.φ0) (r0 : W.Free pf xf true) :
    ¬ Changes W.Only 2 false ∧ ¬ Changes W.Only 3 true := by
  by_cases d0 : W.Free pf xf false
  · have no : ¬ Changes W.Only 2 false := fun c =>
      atTie (World.game_regular h) hk ((World.free_iff h true).2 r0)
        ((World.free_iff h false).2 d0) ((World.changes_iff h 2 false).mp c)
    exact ⟨no, fun c => no c.tail⟩
  · exact (World.bounds h).2.2.1 hk d0
#print axioms weakRepay
end Review
