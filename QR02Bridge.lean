import QR02OilGame
import QR02Guarantee
noncomputable section
open Set QR01
namespace QR02.Oil

variable (w : Oil) (D : Debtor) (G : ℝ → ℝ) (α βh : ℝ)

/-- The capacity here is the equilibrium free quantity. This firm represents a fiscal
account on the attainable interval, not a second physical producer. -/
def world : World := ⟨w.utility, w.third, w.cost, w.xf, D, G, α, βh⟩

lemma buys_iff (P z : ℝ) : (w.world D G α βh).Buys P z ↔ z = w.purchase P :=
  w.importer_iff P z

lemma purchase_at {x : ℝ} (hx : 0 ≤ x) : w.purchase (w.price x) = w.θ*x := by
  unfold purchase price
  rw [sub_sub_cancel, max_eq_left (mul_nonneg w.hθ.le hx)]

lemma world_cost : ConvexOn ℝ (Icc 0 w.xf) w.cost := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  change w.cost (a*x+b*y) ≤ a*w.cost x + b*w.cost y
  apply sub_nonneg.mp
  have h : a*w.cost x + b*w.cost y - w.cost (a*x+b*y) = 3*a*b*(x-y)^2/8 := by
    rw [show b = 1-a by linarith]
    unfold cost
    ring
  rw [h]; positivity

lemma world_supply {u : ℝ} (hu : u ∈ Icc 0 w.xf) :
    w.price w.xf * u - w.cost u ≤ w.price w.xf * w.xf - w.cost w.xf := by
  have hp : 0 ≤ w.price w.xf - w.d/2 - 3*(w.xf+u)/8 := by
    have h := hu.2
    unfold price xf at *
    linarith [w.ht]
  unfold cost
  linarith [mul_nonneg (sub_nonneg.mpr hu.2) hp]

lemma world_regular (hd : D.Regular) (hg : Monotone G) (ha : 0 ≤ α)
    (hb : 0 ≤ D.κ + βh * D.B) :
    (w.world D G α βh).Regular (w.price w.xf) w.xf (w.θ*w.xf) := by
  have buys : ∀ x : ℝ, 0 ≤ x → (w.world D G α βh).Buys (w.price x) (w.θ*x) :=
    fun x hx => (w.buys_iff D G α βh _ _).mpr (w.purchase_at hx).symm
  have clear : ∀ x : ℝ, w.θ*x + w.third (w.price x) = x := by
    intro x; unfold third price; ring
  refine ⟨hd, w.world_cost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, ha, hb⟩
  · change ContinuousOn w.cost _
    unfold cost; fun_prop
  · change w.cost 0 = 0
    simp [cost]
  · intro p _ q _ hpq
    change w.third q < w.third p
    unfold third
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith [w.hθ1])
  · refine ⟨w.price_pos le_rfl, ⟨w.xf_pos.le,le_min le_rfl le_rfl⟩,
      fun x hx => w.world_supply ⟨hx.1,hx.2.trans (min_le_left _ _)⟩,buys _ w.xf_pos.le,clear _⟩
  · intro z hz
    exact ((w.buys_iff D G α βh _ _).mp hz).trans (w.purchase_at w.xf_pos.le)
  · intro p _
    exact ⟨w.purchase p,(w.buys_iff D G α βh _ _).mpr rfl⟩
  · intro x hx
    exact ⟨_,_,w.price_pos hx.2,buys x hx.1,clear x⟩

lemma single : (w.world D G α βh).SingleDemand (w.price w.xf) :=
  fun p _ _ _ h k => ((w.buys_iff D G α βh p _).mp h).trans ((w.buys_iff D G α βh p _).mp k).symm

lemma world_functions (h : (w.world D G α βh).Regular (w.price w.xf) w.xf (w.θ*w.xf))
    {x : ℝ} (hx : x ∈ Icc 0 w.xf) :
    let W := w.world D G α βh
    W.price x = w.price x ∧ W.bought x = w.θ*x ∧
    (W.game w.xf).ρ x = w.revenue x ∧ (W.game w.xf).S x = w.surplus x := by
  let W := w.world D G α βh
  have e : w.price x = W.price x := by
    refine World.price_unique h hx (w.price_pos hx.2)
      ((w.buys_iff D G α βh _ (w.θ*x)).mpr (w.purchase_at hx.1).symm) ?_
    change w.θ*x + w.third (w.price x) = x
    unfold third price; ring
  have eb : W.bought x = w.θ*x := by
    have hb := (w.buys_iff D G α βh _ _).mp (World.price_spec h hx).2.1
    change W.bought x = w.purchase (W.price x) at hb
    rw [← e] at hb
    exact hb.trans (w.purchase_at hx.1)
  refine ⟨e.symm, eb, ?_, ?_⟩
  · change W.price x*x-w.cost x = x*w.price x - w.cost x
    rw [← e,mul_comm]
  · change w.utility (W.bought x) - W.price x * W.bought x = w.surplus x
    rw [eb,←e]
    exact w.sanctioner_alloc x

theorem share_threshold (hd : D.Regular) (hs : StrictMono G) (hc : Continuous G)
    (ha : 0 ≤ α) (hb : 0 < D.κ + βh*D.B) (hk : D.κ < D.φ0)
    (hf : ¬ D.Best true (D.y0+w.revenue w.xf))
    (he : ∃ x ∈ Icc 0 w.xf, D.Best true (D.y0+w.revenue x)) :
    let W := w.world D G α βh
    ((∀ V z, V.Regular (w.price w.xf) w.xf z → World.Division W V (w.price w.xf) →
       ¬ Changes V.Only 1 false) ↔ w.revenue w.xf ≤ D.φ0-D.κ) ∧
    ((∀ V z, V.Regular (w.price w.xf) w.xf z → World.Division W V (w.price w.xf) →
       ¬ Changes V.OnlyT 1 false) ↔ w.revenue w.xf ≤ D.φ0-D.κ) := by
  let W := w.world D G α βh
  have h := w.world_regular D G α βh hd hs.monotone ha hb.le
  have eq : w.price w.xf * w.xf - W.C w.xf = w.revenue w.xf := by
    change w.price w.xf * w.xf - w.cost w.xf = w.xf * w.price w.xf - w.cost w.xf
    ring
  have hf' : ¬ W.Free (w.price w.xf) w.xf true := by
    unfold World.Free
    rw [eq]; exact hf
  have he' : ∃ y, (W.game w.xf).Adm y true := by
    obtain ⟨x,hx,hb'⟩ := he
    refine ⟨x,hx,?_⟩
    change D.Best true (D.y0 + ((w.world D G α βh).game w.xf).ρ x)
    rw [(w.world_functions D G α βh h hx).2.2.1]; exact hb'
  have h1 := World.guaranteed_back h (w.single D G α βh) hs hc hb hf' hk he'
  have h2 := World.guaranteed_priority_back h (w.single D G α βh) hs hc hb hf' hk he'
  exact ⟨h1.trans (by rw [←eq]; rfl),h2.trans (by rw [←eq]; rfl)⟩

end QR02.Oil
