import QR02ExistShape
import BackThree

/-!
Exact nonexistence sets. Use the linear-market primitives, changing the
damage function where indicated. The economic equilibrium is checked again.
-/
open Set Filter Topology QR01 QR01.Lin
namespace QR02.Examples

noncomputable def alter (l : Lin) (G : ℝ → ℝ) : World := {l.world with G := G}
noncomputable abbrev side (l : Lin) (G : ℝ → ℝ) := World.game (alter l G) l.cap

variable {l : Lin} {G : ℝ → ℝ}

lemma alter_regular (hl : l.Ok) (hm : Monotone G) :
    (alter l G).Regular (l.A-l.cap) l.cap 1 := by
  have h := world_regular hl
  exact ⟨h.debtor,h.cost_convex,h.cost_cont,h.cost_zero,h.others,
    ⟨h.free.price,h.free.quantity,h.free.supply,h.free.buys,h.free.clear⟩,
    h.free_unique,h.purchase,h.absorb,hm,h.α_nonneg,h.debt_nonneg⟩

lemma side_market (hl : l.Ok) (hm : Monotone G) {x : ℝ} (hx : x ∈ Icc 0 l.cap) :
    (side l G).ρ x = x*(l.A-x) ∧ (side l G).S x = 1 + x := by
  have h := alter_regular hl hm
  obtain ⟨_, hb, _⟩ := World.price_spec h hx
  have hp : 0 < l.A - x := sub_pos.mpr (hx.2.trans_lt hl.capA)
  have hp' : l.A-x ≤ l.A := sub_le_self _ hx.1
  have hu : World.price (alter l G) x = l.A - x := by
    refine (World.price_unique h hx (z := 1) hp ((buys_iff hl hp hp' 1).2 rfl) ?_).symm
    show (1:ℝ) + (l.A - (l.A - x) - 1) = x
    ring
  have hz : World.bought (alter l G) x = 1 := by
    rw [hu] at hb
    exact (buys_iff hl hp hp' _).mp hb
  constructor
  · show World.price (alter l G) x * x - 0 = x * (l.A-x)
    rw [hu]; ring
  · show (l.A+1) * min (World.bought (alter l G) x) 1 -
      World.price (alter l G) x * World.bought (alter l G) x = 1+x
    rw [hz,hu,min_self]; ring

lemma side_best (hl : l.Ok) (hm : Monotone G) {x : ℝ} (hx : x ∈ Icc 0 l.cap) (r : Bool) :
    (side l G).D.Best r ((side l G).res x) ↔
      if r then 0 ≤ l.Δ * (x*(l.A-x)-l.rh) else l.Δ * (x*(l.A-x)-l.rh) ≤ 0 := by
  unfold Game.res
  rw [(side_market hl hm hx).1]
  exact best_iff hl (mul_nonneg hx.1 (sub_nonneg.mpr (hx.2.trans hl.capA.le))) r

lemma side_pay (hl : l.Ok) (hm : Monotone G) {x : ℝ} (hx : x ∈ Icc 0 l.cap) (η : ℝ) (r : Bool) :
    (side l G).pay η x r =
      1+x+(if r then l.α*(l.φ0+l.Δ+1/2*l.B) else 0) -
      η * G (l.e + x*(l.A-x) - if r then l.Δ else 0) := by
  obtain ⟨hρ,hs⟩ := side_market hl hm hx
  unfold Game.pay Game.harm Debtor.war Game.res
  rw [hρ,hs]
  have hw : (side l G).D.y0 + x*(l.A-x) - (side l G).D.now r =
      l.e+x*(l.A-x) - if r then l.Δ else 0 := by
    change l.φ0+l.e+x*(l.A-x) - (if r then l.φ0+l.Δ else l.φ0) = _
    cases r <;> simp <;> ring
  rw [hw]
  rfl

lemma lin_shadow (hl : l.Ok) (hΔ : l.Δ < 0) {η : ℝ} (hn : η ∈ l.world.MissingT) :
    ∃ b ∈ Icc 0 l.cap, b*(l.A-b) = l.rh ∧ ∀ x ∈ Icc 0 l.cap,
      x*(l.A-x) ≤ l.rh → l.linPay η x true < l.linPay η b false := by
  have h := world_regular hl
  obtain ⟨_,b,hb,hg⟩ := (World.no_optT_iff h (show Continuous l.world.G from continuous_id) hn.1).mp hn.2
  have hr := World.game_regular h
  have he := ((Game.borderT_last hr b).mp hb).1
  have hk : (World.game l.world l.cap).D.κ < (World.game l.world l.cap).D.φ0 := by
    show l.φ0+l.Δ < l.φ0; linarith
  have hbd := Game.dt_close_adm hr hk he.2
  have hi : b ∈ Icc 0 l.cap := he.1.1
  have h1 := (side_best hl (G := id) monotone_id hi true).mp he.1.2
  have h2 := (side_best hl (G := id) monotone_id hi false).mp hbd.2
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  have hz : b*(l.A-b) = l.rh := by
    have hp := (mul_eq_zero.mp (le_antisymm h2 h1)).resolve_left hΔ.ne
    exact sub_eq_zero.mp hp
  refine ⟨b,hi,hz,fun x hx he' => ?_⟩
  have ha : (side l id).AdmT x true := by
    refine ⟨hx,(side_best hl monotone_id hx true).mpr ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos hΔ.le (sub_nonpos.mpr he')
  have hp : (side l id).pay η x true < (side l id).pay η b false :=
    ((side l id).gapT_pay η b).mp hg x true ha
  rw [side_pay hl monotone_id hx, side_pay hl monotone_id hi] at hp
  exact hp

/-- The open interval in back is the *entire* nonexistence set. -/
theorem back_exact : back.world.MissingT = Ioo (3/5) (9/7) := by
  ext η
  constructor
  · intro hn
    obtain ⟨b,hi,hz,hp⟩ := lin_shadow back_ok (by norm_num [back]) hn
    have h1 := hp 3 (by norm_num [back]) (by norm_num [back])
    have h2 := hp 0 (by norm_num [back]) (by norm_num [back])
    norm_num [back] at hz
    have hb : b ≤ 5/2 := by nlinarith
    unfold linPay at h1 h2
    rw [show b*(back.A-b)=back.rh from hz] at h1 h2
    norm_num [back] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    refine ⟨by linarith,?_⟩
    rintro ⟨r,q,p,x,z,ho⟩
    exact back_tie_no_optimum h1 h2 q p x z r ho

theorem back3_exact : back3.world.MissingT = Ioi 1 := by
  ext η
  constructor
  · intro hn
    obtain ⟨b,hi,hz,hp⟩ := lin_shadow back3_ok (by norm_num [back3]) hn
    have h1 := hp 0 (by norm_num [back3]) (by norm_num [back3])
    have hle : b ≤ 6 := hi.2
    norm_num [back3] at hz
    have hb : b ≤ 3 := by nlinarith
    unfold linPay at h1
    rw [show b*(back3.A-b)=back3.rh from hz] at h1
    norm_num [back3] at h1
    show 1 < η
    linarith
  · intro h1
    change 1 < η at h1
    refine ⟨by linarith,?_⟩
    rintro ⟨r,q,p,x,z,ho⟩
    exact Review.backThreeGap h1 q p x z r ho

end QR02.Examples
