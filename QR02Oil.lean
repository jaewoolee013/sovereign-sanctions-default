import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section

/-!
Domestic and foreign competitive oil markets. Domestic households and firms trade at
p. The state sells export permits by competitive auction, so it receives the trading
margin. Foreign quantities are z (sanctioner) and y (third country's net purchases).
In equilibrium both are nonnegative. A net exporter position for the third country
off equilibrium pins down the foreign price even when the quota is zero.
-/
namespace QR02

structure Oil where
  d : ℝ
  A : ℝ
  θ : ℝ
  hd : 0 < d
  hA : d < A
  ht : A < 4*d
  hθ : 0 < θ
  hθ1 : θ < 1

namespace Oil

structure Allocation where
  p : ℝ
  P : ℝ
  s : ℝ
  c : ℝ
  x : ℝ
  z : ℝ
  y : ℝ

def profit (p s : ℝ) : ℝ := p*s - s^2/2

def MaxNonneg (f : ℝ → ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ v : ℝ, 0 ≤ v → f v ≤ f u

def MaxNet (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ v : ℝ, f v ≤ f u

def Arbitrage (p P q x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ q ∧ ∀ v : ℝ, 0 ≤ v → v ≤ q → (P-p)*v ≤ (P-p)*x

def quad (a b u : ℝ) : ℝ := a*u - u^2/(2*b)

theorem quad_diff (a b u : ℝ) (hb : 0 < b) :
    quad a b (b*a) - quad a b u = (u-b*a)^2/(2*b) := by
  unfold quad
  field_simp
  ring

theorem quad_net (a b u : ℝ) (hb : 0 < b) :
    MaxNet (quad a b) u ↔ u = b*a := by
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < (u-b*a)^2/(2*b) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (by positivity)
    rw [← quad_diff a b u hb] at hpos
    exact (not_lt.mpr (h (b*a))) (sub_pos.mp hpos)
  · rintro rfl v
    apply sub_nonneg.mp
    rw [quad_diff _ _ _ hb]
    positivity

theorem quad_nonneg (a b u : ℝ) (hb : 0 < b) :
    MaxNonneg (quad a b) u ↔ u = max (b*a) 0 := by
  rcases le_total 0 (b*a) with ha|ha
  · rw [max_eq_left ha]
    constructor
    · intro h
      apply (quad_net a b u hb).mp
      intro v
      exact le_trans ((quad_net a b (b*a) hb).mpr rfl v) (h.2 _ ha)
    · rintro rfl
      exact ⟨ha, fun v _ => (quad_net a b (b*a) hb).mpr rfl v⟩
  · rw [max_eq_right ha]
    have ha' : a ≤ 0 := by
      by_contra! h
      exact not_lt.mpr ha (mul_pos hb h)
    constructor
    · intro h
      by_contra hn
      have hu := h.1
      have hneg := mul_nonpos_of_nonpos_of_nonneg ha' hu
      have hv : 0 < u^2/(2*b) := div_pos (sq_pos_of_ne_zero hn) (by positivity)
      have hp := h.2 0 le_rfl
      unfold quad at hp
      simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero] at hp
      linarith
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      intro v hv
      have hneg := mul_nonpos_of_nonpos_of_nonneg ha' hv
      have hsq : 0 ≤ v^2/(2*b) := by positivity
      unfold quad
      simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero]
      linarith

variable (w : Oil)

def domestic (c : ℝ) : ℝ := 2*w.d*c - c^2/2
def utility (z : ℝ) : ℝ := w.A*z - z^2/(2*w.θ)
def utility3 (y : ℝ) : ℝ := w.A*y - y^2/(2*(1-w.θ))

def purchase (P : ℝ) : ℝ := max (w.θ*(w.A-P)) 0
def third (P : ℝ) : ℝ := (1-w.θ)*(w.A-P)

structure Equilibrium (q : ℝ) (t : Allocation) : Prop where
  hp : 0 ≤ t.p
  hP : 0 ≤ t.P
  firm : MaxNonneg (profit t.p) t.s
  home : MaxNonneg (fun c => w.domestic c - t.p*c) t.c
  importer : MaxNonneg (fun z => w.utility z - t.P*z) t.z
  other : MaxNet (fun y => w.utility3 y - t.P*y) t.y
  exportOpt : Arbitrage t.p t.P q t.x
  domesticClear : t.s = t.c + t.x
  foreignClear : t.x = t.z + t.y

theorem firm_iff (p s : ℝ) (hp : 0 ≤ p) : MaxNonneg (profit p) s ↔ s = p := by
  have h : profit p = quad p 1 := by funext u; unfold profit quad; ring
  rw [h, quad_nonneg _ _ _ (by norm_num), one_mul, max_eq_left hp]

theorem home_iff (p c : ℝ) :
    MaxNonneg (fun v => w.domestic v - p*v) c ↔ c = max (2*w.d-p) 0 := by
  have h : (fun v => w.domestic v - p*v) = quad (2*w.d-p) 1 := by
    funext u; unfold domestic quad; ring
  rw [h, quad_nonneg _ _ _ (by norm_num), one_mul]

theorem importer_iff (P z : ℝ) :
    MaxNonneg (fun v => w.utility v - P*v) z ↔ z = w.purchase P := by
  have h : (fun v => w.utility v - P*v) = quad (w.A-P) w.θ := by
    funext u; unfold utility quad; ring
  rw [h, quad_nonneg _ _ _ w.hθ]
  rfl

theorem other_iff (P y : ℝ) :
    MaxNet (fun v => w.utility3 v - P*v) y ↔ y = w.third P := by
  have h : (fun v => w.utility3 v - P*v) = quad (w.A-P) (1-w.θ) := by
    funext u; unfold utility3 quad; ring
  rw [h, quad_net _ _ _ (sub_pos.mpr w.hθ1)]
  rfl

def xf : ℝ := 2*(w.A-w.d)/3
def price (x : ℝ) : ℝ := w.A-x
def localPrice (x : ℝ) : ℝ := w.d+x/2
def alloc (x : ℝ) : Allocation :=
  ⟨w.localPrice x, w.price x, w.localPrice x, w.d-x/2, x, w.θ*x, (1-w.θ)*x⟩

def cost (x : ℝ) : ℝ := w.d*x/2+3*x^2/8
def revenue (x : ℝ) : ℝ := x*w.price x - w.cost x
def surplus (x : ℝ) : ℝ := w.θ*x^2/2
def national (x : ℝ) : ℝ := x*w.price x - (w.d*x+x^2/4)

theorem xf_pos : 0 < w.xf := by unfold xf; linarith [w.hA]
theorem xf_lt : w.xf < 2*w.d := by unfold xf; linarith [w.ht]
theorem price_pos {x : ℝ} (h : x ≤ w.xf) : 0 < w.price x := by
  unfold price
  unfold xf at h
  linarith [w.hd, w.hA]

theorem clearing_price {x P : ℝ} (hx : 0 ≤ x)
    (h : x = w.purchase P + w.third P) : P = w.price x := by
  unfold purchase third at h
  have hP : P ≤ w.A := by
    by_contra! hp
    have ha := sub_neg.mpr hp
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos w.hθ.le ha.le)] at h
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr w.hθ1) ha]
  rw [max_eq_left (mul_nonneg w.hθ.le (sub_nonneg.mpr hP))] at h
  unfold price
  linarith

theorem domestic_price {x p P : ℝ} (hP : P = w.price x)
    (h : p = max (2*w.d-p) 0 + x) (h0 : (P-p)*0 ≤ (P-p)*x) :
    p = w.localPrice x := by
  have hp : p ≤ 2*w.d := by
    by_contra! ha
    rw [max_eq_right (by linarith : 2*w.d-p ≤ 0)] at h
    have hxp : 0 < x := by linarith [w.hd]
    unfold price at hP
    have hdiff : P-p < 0 := by linarith [w.ht]
    linarith [mul_neg_of_neg_of_pos hdiff hxp]
  rw [max_eq_left (by linarith : 0 ≤ 2*w.d-p)] at h
  unfold localPrice
  linarith

theorem eq_min {x q : ℝ} (h : Arbitrage (w.localPrice x) (w.price x) q x) :
    x = min q w.xf := by
  obtain ⟨hx,hq,ho⟩ := h
  have hxe : x ≤ w.xf := by
    by_contra! hh
    have hg : w.price x - w.localPrice x < 0 := by
      unfold price localPrice
      unfold xf at hh
      linarith
    have hxp : 0 < x := lt_trans w.xf_pos hh
    have hz := ho 0 le_rfl (hx.trans hq)
    linarith [mul_neg_of_neg_of_pos hg hxp]
  apply le_antisymm (le_min hq hxe)
  by_contra! hmin
  have hq' : x < q := lt_of_lt_of_le hmin (min_le_left _ _)
  have hxf : x < w.xf := lt_of_lt_of_le hmin (min_le_right _ _)
  have hg : 0 < w.price x - w.localPrice x := by
    unfold price localPrice
    unfold xf at hxf
    linarith
  exact not_lt.mpr (ho q (hx.trans hq) le_rfl) (mul_lt_mul_of_pos_left hq' hg)

theorem equilibrium_necessary {q : ℝ} {t : Allocation} (h : w.Equilibrium q t) :
    0 ≤ q ∧ t = w.alloc (min q w.xf) := by
  have hs := (firm_iff t.p t.s h.hp).mp h.firm
  have hc := (w.home_iff t.p t.c).mp h.home
  have hz := (w.importer_iff t.P t.z).mp h.importer
  have hy := (w.other_iff t.P t.y).mp h.other
  have hx := h.exportOpt.1
  have hq := hx.trans h.exportOpt.2.1
  have hP := w.clearing_price hx (show t.x = w.purchase t.P + w.third t.P by
    rw [← hz, ← hy, h.foreignClear])
  have hp := w.domestic_price hP (show t.p = max (2*w.d-t.p) 0 + t.x by
    rw [← hc, ← hs, h.domesticClear]) (h.exportOpt.2.2 _ le_rfl hq)
  have ho := h.exportOpt
  rw [hp, hP] at ho
  have hmin := w.eq_min ho
  have hc' : t.c = w.d-t.x/2 := by
    unfold localPrice at hp
    linarith [h.domesticClear]
  have hz' : t.z = w.θ*t.x := by
    rw [hz, hP]
    unfold purchase price
    rw [sub_sub_cancel, max_eq_left (mul_nonneg w.hθ.le hx)]
  have hy' : t.y = (1-w.θ)*t.x := by
    rw [hy, hP]
    unfold third price
    rw [sub_sub_cancel]
  refine ⟨hq, ?_⟩
  rw [← hmin]
  unfold alloc
  rw [← hy', ← hz', ← hc', ← hp, ← hP]
  conv_rhs => arg 3; rw [← hs]

theorem alloc_equilibrium {x q : ℝ} (hx : 0 ≤ x) (he : x ≤ w.xf)
    (hq : x ≤ q) (hbind : x = q ∨ x = w.xf) :
    w.Equilibrium q (w.alloc x) := by
  have hp : 0 < w.localPrice x := by unfold localPrice; linarith [w.hd]
  have hc : 0 < w.d - x/2 := by linarith [w.xf_lt]
  refine ⟨hp.le, (w.price_pos he).le, (firm_iff _ _ hp.le).mpr rfl,
    (w.home_iff _ _).mpr ?_, (w.importer_iff _ _).mpr ?_, (w.other_iff _ _).mpr ?_,
    ⟨hx,hq,?_⟩, ?_, ?_⟩
  · change w.d-x/2 = max (2*w.d-w.localPrice x) 0
    unfold localPrice
    rw [max_eq_left (by linarith : 0 ≤ 2*w.d-(w.d+x/2))]
    ring
  · change w.θ*x = w.purchase (w.price x)
    unfold purchase price
    rw [sub_sub_cancel, max_eq_left (mul_nonneg w.hθ.le hx)]
  · change (1-w.θ)*x = w.third (w.price x)
    unfold third price
    rw [sub_sub_cancel]
  · intro v _ hv
    change (w.price x-w.localPrice x)*v ≤ (w.price x-w.localPrice x)*x
    rcases hbind with h|h
    · have hg : 0 ≤ w.price x-w.localPrice x := by
        unfold price localPrice
        unfold xf at he
        linarith
      exact mul_le_mul_of_nonneg_left (hv.trans h.ge) hg
    · have hg : w.price x-w.localPrice x = 0 := by
        unfold price localPrice
        unfold xf at h
        linarith
      rw [hg, zero_mul, zero_mul]
  · change w.localPrice x = w.d-x/2+x
    unfold localPrice
    ring
  · change x = w.θ*x+(1-w.θ)*x
    ring

theorem equilibrium_iff {q : ℝ} {t : Allocation} :
    w.Equilibrium q t ↔ 0 ≤ q ∧ t = w.alloc (min q w.xf) := by
  refine ⟨w.equilibrium_necessary, ?_⟩
  rintro ⟨hq,rfl⟩
  exact w.alloc_equilibrium (le_min hq w.xf_pos.le) (min_le_right _ _) (min_le_left _ _)
    (min_choice _ _)

theorem equilibrium_unique {q : ℝ} (hq : 0 ≤ q) :
    ∃! t, w.Equilibrium q t := by
  exact ⟨_, w.equilibrium_iff.mpr ⟨hq,rfl⟩, fun _ h => (w.equilibrium_iff.mp h).2⟩

end Oil
end QR02
