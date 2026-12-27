import QR02Bridge
noncomputable section
open Set QR01
namespace QR02.Oil

variable (w : Oil) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)

/-- Policy and physical allocation. priority=false permits either best reply.
priority=true requires repayment whenever it is a best reply. -/
def response (priority : Bool) (m : ℝ) (r : Bool) : Prop :=
  if priority then (if r then D.Best true m else ¬ D.Best true m)
  else D.Best r m

def play (priority : Bool) (q : ℝ) (t : Allocation) (r : Bool) : Prop :=
  w.Equilibrium q t ∧ response D priority (D.y0 + w.treasury t) r

def welfare (η : ℝ) (t : Allocation) (r : Bool) : ℝ :=
  w.sanctioner t + (if r then L else 0) - η * G (D.war r (D.y0 + w.treasury t))

def opt (priority : Bool) (η q : ℝ) (t : Allocation) (r : Bool) : Prop :=
  w.play D priority q t r ∧ ∀ q' t' s, w.play D priority q' t' s →
    w.welfare D G L η t' s ≤ w.welfare D G L η t r

def out (priority : Bool) (η : ℝ) (r : Bool) : Prop :=
  ∃ q t, w.opt D G L priority η q t r

def only (priority : Bool) (η : ℝ) (r : Bool) : Prop :=
  w.out D G L priority η r ∧ ¬ w.out D G L priority η (!r)

def admissible (g : Game) (priority : Bool) (x : ℝ) (r : Bool) :=
  if priority then g.AdmT x r else g.Adm x r

lemma allocation_reduce {q : ℝ} {t : Allocation} {r u : Bool} (hp : w.play D u q t r) :
    admissible (w.game D G L) u t.x r ∧
    ∀ η, w.welfare D G L η t r = (w.game D G L).pay η t.x r := by
  obtain ⟨hF,hS,-⟩ := w.accounts hp.1
  have hq := w.equilibrium_iff.mp hp.1
  have hx : t.x ∈ Icc 0 w.xf := by
    rw [hq.2]; exact ⟨le_min hq.1 w.xf_pos.le,min_le_right _ _⟩
  have hr := hp.2
  rw [hF] at hr
  constructor
  · cases u <;> exact ⟨hx,hr⟩
  · intro η; unfold welfare; rw [hF,hS]; rfl

lemma allocation_lift {x : ℝ} {r u : Bool} (ha : admissible (w.game D G L) u x r) :
    w.play D u x (w.alloc x) r := by
  have hh : x ∈ Icc 0 w.xf ∧ response D u (D.y0+w.revenue x) r := by
    cases u <;> exact ha
  refine ⟨w.equilibrium_iff.mpr ⟨hh.1.1,by rw [min_eq_left hh.1.2]⟩, ?_⟩
  rw [w.treasury_alloc]; exact hh.2

theorem policy_iff (u : Bool) (η : ℝ) (r : Bool) :
    w.out D G L u η r ↔
    ∃ x, admissible (w.game D G L) u x r ∧ ∀ y s, admissible (w.game D G L) u y s →
      (w.game D G L).pay η y s ≤ (w.game D G L).pay η x r := by
  constructor
  · rintro ⟨q,t,hp,ho⟩
    obtain ⟨ha,hb⟩ := w.allocation_reduce D G L hp
    refine ⟨_,ha,fun y s hy => ?_⟩
    have h := w.allocation_lift D G L hy
    have ht := ho _ _ _ h
    rw [hb η,(w.allocation_reduce D G L h).2 η] at ht
    exact ht
  · rintro ⟨x,hx,ho⟩
    have hp := w.allocation_lift D G L hx
    refine ⟨_,_,hp,fun q t s ht => ?_⟩
    obtain ⟨ha,hb⟩ := w.allocation_reduce D G L ht
    rw [hb η,(w.allocation_reduce D G L hp).2 η]
    exact ho _ _ ha

theorem out_priority (η : ℝ) (r : Bool) :
    w.out D G L true η r ↔ (w.game D G L).OutT η r := w.policy_iff D G L true η r

theorem out_original (η : ℝ) (r : Bool) :
    w.out D G L false η r ↔ (w.game D G L).Out η r := w.policy_iff D G L false η r

theorem only_priority : w.only D G L true = (w.game D G L).OnlyT := by
  funext η r; exact propext (and_congr (w.out_priority _ _ _ _ _) (not_congr (w.out_priority _ _ _ _ _)))

theorem only_original : w.only D G L false = (w.game D G L).Only := by
  funext η r; exact propext (and_congr (w.out_original _ _ _ _ _) (not_congr (w.out_original _ _ _ _ _)))

theorem physical_priority_best (hd : D.Regular) {q : ℝ} {t : Allocation} {r : Bool}
    (hp : w.play D true q t r) : D.Best r (D.y0 + w.treasury t) := by
  have reg := w.game_regular hd (show Monotone (fun _ => (0:ℝ)) from monotone_const) (le_refl (0:ℝ))
  have ha := (w.allocation_reduce D (fun _ => 0) 0 hp).1
  rw [(w.accounts hp.1).1]
  exact (Game.admT_adm reg ha).2

end QR02.Oil
