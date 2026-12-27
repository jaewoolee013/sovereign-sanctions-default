import QR02OilSlope
import QR02Physical

/-!
The direct fiscal reduction is independent of any representative exporter with
convex extraction cost. The two conditions characterize when the latter is
also possible on the attained interval with the same export price and quantity.
-/
noncomputable section
open QR01 Set
namespace QR02.Oil
variable (w : QR02.Oil) (s : Shares) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)

theorem projection_iff :
    (∃ C : ℝ → ℝ, ConvexOn ℝ (Icc 0 w.xf) C ∧
      (∀ x ∈ Icc 0 w.xf, w.price x*x-C x = w.cash s x) ∧
      (∀ x ∈ Icc 0 w.xf, w.price w.xf*x-C x ≤ w.price w.xf*w.xf-C w.xf)) ↔
    s.h ≤ -1 ∧ 0 ≤ w.k s + (2*s.h+1)*w.xf := by
  constructor
  · rintro ⟨C,hc,he,hm⟩
    have eq := w.imputed_forced s he
    have h := (w.imputed_convex s).mp (hc.congr eq)
    refine ⟨h,(w.imputed_supply s h).mp (fun x hx => ?_)⟩
    rw [← eq hx,← eq (show w.xf ∈ Icc 0 w.xf from ⟨w.xf_pos.le,le_rfl⟩)]
    exact hm x hx
  · rintro ⟨h,hm⟩
    exact ⟨w.imputed s,(w.imputed_convex s).mpr h,fun x _ => w.imputed_account s x,
      (w.imputed_supply s h).mpr hm⟩

def sharePlay (u : Bool) (q : ℝ) (t : Allocation) (r : Bool) : Prop :=
  w.Equilibrium q t ∧ response D u (D.y0 + w.income s t) r

def sharePay (η : ℝ) (t : Allocation) (r : Bool) : ℝ :=
  w.sanctioner t + (if r then L else 0) - η * G (D.war r (D.y0 + w.income s t))

def shareOpt (u : Bool) (η q : ℝ) (t : Allocation) (r : Bool) : Prop :=
  w.sharePlay s D u q t r ∧ ∀ q' t' r', w.sharePlay s D u q' t' r' →
    w.sharePay s D G L η t' r' ≤ w.sharePay s D G L η t r

def shareOut (u : Bool) (η : ℝ) (r : Bool) : Prop :=
  ∃ q t, w.shareOpt s D G L u η q t r

def shareOnly (u : Bool) (η : ℝ) (r : Bool) : Prop :=
  w.shareOut s D G L u η r ∧ ¬ w.shareOut s D G L u η (!r)

lemma share_admissible {u : Bool} {q : ℝ} {t : Allocation} {r : Bool}
    (h : w.Equilibrium q t) :
    w.sharePlay s D u q t r ↔ admissible (w.shared s D G L) u t.x r := by
  have he := w.equilibrium_iff.mp h
  have hx : t.x ∈ Icc 0 w.xf := by
    rw [he.2]; exact ⟨le_min he.1 w.xf_pos.le,min_le_right _ _⟩
  unfold sharePlay
  rw [w.income_of_equilibrium s h]
  constructor
  · intro hy
    cases u <;> exact ⟨hx,hy.2⟩
  · intro hy
    cases u <;> exact ⟨h,hy.2⟩

lemma share_value {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) (η : ℝ) (r : Bool) :
    w.sharePay s D G L η t r = (w.shared s D G L).pay η t.x r := by
  unfold sharePay
  rw [w.income_of_equilibrium s h,(w.accounts h).2.1]
  rfl

theorem share_opt_iff {q : ℝ} {t : Allocation} (h : w.Equilibrium q t)
    (u : Bool) (η : ℝ) (r : Bool) :
    w.shareOpt s D G L u η q t r ↔
      (if u then (w.shared s D G L).OptT η t.x r else (w.shared s D G L).Opt η t.x r) := by
  let H := w.shared s D G L
  have he : (if u then H.OptT η t.x r else H.Opt η t.x r) ↔
      admissible H u t.x r ∧ ∀ y r', admissible H u y r' →
        H.pay η y r' ≤ H.pay η t.x r := by cases u <;> rfl
  rw [he]
  constructor
  · rintro ⟨hp,ho⟩
    refine ⟨(w.share_admissible s D G L h).mp hp, fun y r' hy => ?_⟩
    have hx : y ∈ Icc 0 w.xf := by cases u <;> exact hy.1
    have hm := w.alloc_equilibrium hx.1 hx.2 le_rfl (.inl rfl)
    have hpay := ho y (w.alloc y) r' ((w.share_admissible s D G L hm).mpr hy)
    rw [w.share_value s D G L h,w.share_value s D G L hm] at hpay
    exact hpay
  · rintro ⟨ha,ho⟩
    refine ⟨(w.share_admissible s D G L h).mpr ha,fun q' t' r' hp => ?_⟩
    rw [w.share_value s D G L h,w.share_value s D G L hp.1]
    exact ho _ _ ((w.share_admissible s D G L hp.1).mp hp)

theorem share_out_iff (u : Bool) (η : ℝ) (r : Bool) :
    w.shareOut s D G L u η r ↔
      (if u then (w.shared s D G L).OutT η r else (w.shared s D G L).Out η r) := by
  constructor
  · rintro ⟨q,t,ho⟩
    have h := (w.share_opt_iff s D G L ho.1.1 u η r).mp ho
    cases u <;> exact ⟨t.x,h⟩
  · intro h
    obtain ⟨x,hx,ho⟩ : ∃ x ∈ Icc 0 w.xf, if u then (w.shared s D G L).OptT η x r
        else (w.shared s D G L).Opt η x r := by
      cases u <;> obtain ⟨x,ho⟩ := h <;> exact ⟨x,ho.1.1,ho⟩
    have hm := w.alloc_equilibrium hx.1 hx.2 le_rfl (.inl rfl)
    exact ⟨_,_,(w.share_opt_iff s D G L hm u η r).mpr ho⟩

theorem share_only_eq (u : Bool) :
    w.shareOnly s D G L u =
      (if u then (w.shared s D G L).OnlyT else (w.shared s D G L).Only) := by
  funext η r
  apply propext
  cases u <;> simp only [shareOnly,share_out_iff,Game.Only,Game.OnlyT,
    Bool.false_eq_true,ite_false,ite_true]

theorem share_physical_bound (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L)
    (hk : D.κ < D.φ0) (hf : ¬ D.Best true (D.y0 + w.income s (w.alloc w.xf))) (u : Bool) :
    ¬ Changes (w.shareOnly s D G L u) 3 false ∧
      ∀ r, ¬ Changes (w.shareOnly s D G L u) 4 r := by
  rw [income_alloc] at hf
  have h := w.shared_bound s D G L hd hg hl hk hf
  rw [share_only_eq]
  cases u
  · exact ⟨h.1,h.2.2.1⟩
  · exact ⟨h.2.1,h.2.2.2⟩

theorem shared_not_flat :
    ¬ ((w.shared s D G L).Rising ∧ (w.shared s D G L).Falling) :=
  fun h => w.shared_not_falling s D G L h.2

end QR02.Oil
