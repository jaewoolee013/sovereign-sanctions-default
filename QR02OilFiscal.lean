import QR02OilPermit
import QR02Bridge

/-!
Vary the state share of the producer dividend and the share of permit receipts
retained by the treasury. Remaining receipts accrue to residents through
lump-sum transfers. Shares are applied after trading. Neither share changes
the competitive market. Only increments from the zero-export allocation enter
the game. We characterize when these fiscal accounts can be represented by
the original price-taking exporter with capacity equal to free exports.
-/
noncomputable section
open QR01 Set
namespace QR02.Oil

structure Shares where
  τ : ℝ
  μ : ℝ
  hτ : τ ∈ Icc 0 1
  hμ : μ ∈ Icc 0 1

def full : Shares := ⟨1,1,⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩
def rentsOnly : Shares := ⟨0,1,⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩⟩
def profitsOnly : Shares := ⟨1,0,⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩

def poly (k h x : ℝ) := k*x + h*x^2

lemma quadratic_concave {X : ℝ} (hx : 0 < X) (k h : ℝ) :
    ConcaveOn ℝ (Icc 0 X) (poly k h) ↔ h ≤ 0 := by
  constructor
  · intro hc
    have hv := hc.2 (show (0:ℝ) ∈ Icc 0 X from ⟨le_rfl,hx.le⟩)
      (show X ∈ Icc 0 X from ⟨hx.le,le_rfl⟩)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,poly] at hv
    by_contra! hp
    linarith [mul_pos hp (sq_pos_of_pos hx)]
  · intro hh
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    change a*poly k h x + b*poly k h y ≤ poly k h (a*x+b*y)
    apply sub_nonneg.mp
    have he : poly k h (a*x+b*y) - (a*poly k h x + b*poly k h y) =
        a*b*(x-y)^2*(-h) := by
      rw [show b = 1-a by linarith]
      unfold poly
      ring
    rw [he]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hh)

lemma quadratic_convex {X : ℝ} (hx : 0 < X) (k h : ℝ) :
    ConvexOn ℝ (Icc 0 X) (poly k h) ↔ 0 ≤ h := by
  have e : -(poly k h) = poly (-k) (-h) := by
    funext x
    simp only [Pi.neg_apply,poly]
    ring
  constructor
  · intro hc
    have hn := hc.neg
    rw [e,quadratic_concave hx] at hn
    exact neg_nonpos.mp hn
  · intro h0
    have hn := (quadratic_concave hx (-k) (-h)).mpr (neg_nonpos.mpr h0)
    rw [←e] at hn
    simpa using hn.neg

/-- Concave quadratic maximized at the right endpoint exactly when the
    endpoint's marginal return is nonnegative, including equality. -/
lemma quadratic_end {X : ℝ} (hx : 0 < X) (k h : ℝ) (hh : h ≤ 0) :
    (∀ x ∈ Icc 0 X, poly k h x ≤ poly k h X) ↔ 0 ≤ k + 2*h*X := by
  have diff (x : ℝ) :
      poly k h X - poly k h x = (X-x)*(k+2*h*X-h*(X-x)) := by
    unfold poly
    ring
  constructor
  · intro hmax
    by_contra! hn
    have hv : 0 < 1-h := by linarith
    obtain ⟨δ,hδ,hδ'⟩ := exists_between
      (lt_min hx (div_pos (neg_pos.mpr hn) hv))
    have h1 := (lt_min_iff.mp hδ').1
    have h2 := (lt_div_iff₀ hv).mp (lt_min_iff.mp hδ').2
    have h3 := sub_nonneg.mpr (hmax (X-δ) ⟨by linarith, by linarith⟩)
    rw [diff,sub_sub_cancel] at h3
    exact (mul_neg_of_pos_of_neg hδ (by linarith : k+2*h*X-h*δ < 0)).not_ge h3
  · intro hp x hu
    have he := sub_nonneg.mpr hu.2
    apply sub_nonneg.mp
    rw [diff]
    exact mul_nonneg he (sub_nonneg.mpr
      (le_trans (mul_nonpos_of_nonpos_of_nonneg hh he) hp))

variable (w : QR02.Oil) (s : Shares)

def income (t : Allocation) : ℝ :=
  s.τ*(producer t - profit w.d w.d) + s.μ*rent t

def households (t : Allocation) : ℝ :=
  (1-s.τ)*(producer t - profit w.d w.d) + (1-s.μ)*rent t +
    (w.resident t - w.resident (w.alloc 0))

def k : ℝ := s.τ*w.d/2 + s.μ*(w.A-w.d)
def Shares.h (u : Shares) : ℝ := (u.τ-12*u.μ)/8
def cash : ℝ → ℝ := poly (w.k s) s.h
def imputed : ℝ → ℝ := poly (w.A-w.k s) (-1-s.h)

theorem income_total {t : Allocation} (h : t.s = t.c+t.x) :
    w.income s t + w.households s t = w.total t := by
  rw [w.no_double_count h]
  unfold income households treasury
  ring

theorem income_alloc (x : ℝ) : w.income s (w.alloc x) = w.cash s x := by
  unfold income
  rw [w.producer_alloc,w.rent_alloc]
  unfold cash k Shares.h poly
  ring

theorem income_of_equilibrium {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) :
    w.income s t = w.cash s t.x := by
  rw [(w.equilibrium_iff.mp h).2]
  exact w.income_alloc _ _

theorem cash_full : w.cash full = w.revenue := by
  funext x
  rw [←w.income_alloc,←w.treasury_alloc]
  simp only [income,full,treasury]
  ring

theorem cash_rents (x : ℝ) : w.cash rentsOnly x = (w.A-w.d)*x-3*x^2/2 := by
  rw [←w.income_alloc]
  simp [income,rentsOnly,rent_alloc]

theorem cash_profit (x : ℝ) : w.cash profitsOnly x = w.d*x/2+x^2/8 := by
  rw [←w.income_alloc]
  simp [income,profitsOnly,producer_alloc]

theorem cash_nonneg {x : ℝ} (hx : x ∈ Icc 0 w.xf) : 0 ≤ w.cash s x := by
  rw [←w.income_alloc]
  have ha := hx.2
  unfold xf at ha
  have hb : 0 ≤ w.A-w.d-3*x/2 := by linarith
  have h0 := hx.1
  have hd := w.hd
  unfold income
  rw [w.producer_alloc,w.rent_alloc]
  exact add_nonneg (mul_nonneg s.hτ.1 (by positivity))
    (mul_nonneg s.hμ.1 (by linarith [mul_nonneg h0 hb]))

theorem k_nonneg : 0 ≤ w.k s :=
  add_nonneg (div_nonneg (mul_nonneg s.hτ.1 w.hd.le) (by norm_num))
    (mul_nonneg s.hμ.1 (sub_nonneg.mpr w.hA.le))

theorem k_zero_iff : w.k s = 0 ↔ s.τ = 0 ∧ s.μ = 0 := by
  unfold k
  constructor
  · intro h
    have ha := mul_nonneg s.hτ.1 w.hd.le
    have hb := mul_nonneg s.hμ.1 (sub_nonneg.mpr w.hA.le)
    have h1 : s.τ*w.d = 0 := by linarith
    have h2 : s.μ*(w.A-w.d) = 0 := by linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_right w.hd.ne',
      (mul_eq_zero.mp h2).resolve_right (sub_pos.mpr w.hA).ne'⟩
  · rintro ⟨h1,h2⟩
    simp [h1,h2]

lemma imputed_account (x : ℝ) :
    w.price x*x-w.imputed s x = w.cash s x := by
  unfold price imputed cash poly
  ring

theorem imputed_convex :
    ConvexOn ℝ (Icc 0 w.xf) (w.imputed s) ↔ s.h ≤ -1 := by
  rw [imputed,quadratic_convex w.xf_pos]
  constructor <;> intro h <;> linarith

theorem imputed_supply (hc : s.h ≤ -1) :
    (∀ x ∈ Icc 0 w.xf,
      w.price w.xf*x-w.imputed s x ≤ w.price w.xf*w.xf-w.imputed s w.xf) ↔
      0 ≤ w.k s + (2*s.h+1)*w.xf := by
  have he (x : ℝ) : w.price w.xf*x-w.imputed s x =
      poly (w.k s-w.xf) (1+s.h) x := by
    unfold price imputed poly
    ring
  simp only [he]
  rw [quadratic_end w.xf_pos _ _ (by linarith)]
  constructor <;> intro h <;> linarith

/-- This is the unique imputed cost on the attainable interval whenever both
    the foreign price and the fiscal account are to be preserved pointwise. -/
theorem imputed_forced {C : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 w.xf, w.price x*x-C x = w.cash s x) :
    Set.EqOn C (w.imputed s) (Icc 0 w.xf) := by
  intro x hx
  linarith [h x hx,w.imputed_account s x]

def shadow (D : Debtor) (G : ℝ → ℝ) (α βh : ℝ) : World :=
  {w.world D G α βh with C := w.imputed s}

theorem shadow_regular_iff (D : Debtor) (G : ℝ → ℝ) (α βh : ℝ)
    (hd : D.Regular) (hg : Monotone G) (ha : 0 ≤ α) (hb : 0 ≤ D.κ + βh*D.B) :
    (w.shadow s D G α βh).Regular (w.price w.xf) w.xf (w.θ*w.xf) ↔
      s.h ≤ -1 ∧ 0 ≤ w.k s + (2*s.h+1)*w.xf := by
  constructor
  · intro h
    have hc := (w.imputed_convex s).mp h.cost_convex
    exact ⟨hc,(w.imputed_supply s hc).mp (fun x hx => h.free.supply x
      ⟨hx.1,le_min hx.2 hx.2⟩)⟩
  · rintro ⟨hc,hs⟩
    have hr := w.world_regular D G α βh hd hg ha hb
    refine ⟨hd,(w.imputed_convex s).mpr hc,?_,?_,hr.others,?_,hr.free_unique,
      hr.purchase,hr.absorb,hg,ha,hb⟩
    · change ContinuousOn (w.imputed s) (Icc 0 w.xf)
      unfold imputed poly
      fun_prop
    · change w.imputed s 0 = 0
      simp [imputed,poly]
    · exact ⟨hr.free.price,hr.free.quantity,
        fun x hx => (w.imputed_supply s hc).mpr hs x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩,
        hr.free.buys,hr.free.clear⟩

/-- A private producer and full public permit revenue. Convexity survives,
    while free supply fails even at half the free quantity. -/
theorem rents_counterexample :
    w.Equilibrium w.xf (w.alloc w.xf) ∧
    w.Equilibrium (w.xf/2) (w.alloc (w.xf/2)) ∧
    w.income rentsOnly (w.alloc w.xf) = 0 ∧
    0 < w.income rentsOnly (w.alloc (w.xf/2)) ∧
    ConvexOn ℝ (Icc 0 w.xf) (w.imputed rentsOnly) ∧
    w.price w.xf*w.xf-w.imputed rentsOnly w.xf <
      w.price w.xf*(w.xf/2)-w.imputed rentsOnly (w.xf/2) := by
  have h := w.xf_pos
  have hh : w.xf/2 ≤ w.xf := by linarith
  refine ⟨w.alloc_equilibrium h.le le_rfl le_rfl (.inl rfl),
    w.alloc_equilibrium (by linarith) hh le_rfl (.inl rfl),?_,?_,
    (w.imputed_convex _).mpr (by norm_num [rentsOnly,Shares.h]),?_⟩
  · rw [income_alloc,cash_rents]
    unfold xf
    ring
  · rw [income_alloc,cash_rents]
    have e : w.A-w.d=3*w.xf/2 := by unfold xf; ring
    rw [e]
    linarith [sq_pos_of_pos h]
  · have e (x : ℝ) : w.price w.xf*x-w.imputed rentsOnly x = x*(w.xf-x)/2 := by
      unfold imputed poly k Shares.h rentsOnly price xf
      simp only
      ring
    rw [e,e]
    linarith [sq_pos_of_pos h]

end QR02.Oil
