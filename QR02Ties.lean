import QR02SwitchWeak

noncomputable section
open Set
namespace QR01.WeakFree

/-- No debt claims, no war penalty, and no oil purchases by the sanctioner. -/
def neutral : World := { economy 3 with G := fun _ => 0, α := 0 }

theorem neutral_regular : neutral.Regular 1 3 0 := by
  have h := regular (show (3:ℝ) ≤ 3 from le_rfl)
  exact ⟨h.debtor,h.cost_convex,h.cost_cont,h.cost_zero,h.others,⟨h.free.price,h.free.quantity,h.free.supply,h.free.buys,h.free.clear⟩,h.free_unique,
    h.purchase,h.absorb,monotone_const,le_rfl,h.debt_nonneg⟩

lemma neutral_market {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) :
    (neutral.game 3).ρ x = (4-x)*x ∧ (neutral.game 3).S x = 0 := by
  have hp : 0 < 4-x := by linarith [hx.2]
  have hprice : neutral.price x = 4-x :=
    (World.price_unique neutral_regular hx hp ((buys 3 hp 0).mpr rfl)
      (by change 0+(4-(4-x))=x; ring)).symm
  have hbuy := (World.price_spec neutral_regular hx).2.1
  rw [hprice] at hbuy
  have he := (buys 3 hp _).mp hbuy
  change neutral.price x*x-0=(4-x)*x ∧ 0-neutral.price x * neutral.bought x=0
  rw [he,hprice]
  constructor <;> ring

lemma neutral_opt (η : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (r : Bool) :
    (neutral.game 3).OptT η x r ↔ (r = true ↔ (4-x)*x ≤ 3) := by
  have hb : (neutral.game 3).D.Best true ((neutral.game 3).res x) ↔ (4-x)*x ≤ 3 := by
    unfold Game.res
    rw [(neutral_market hx).1, ← (market le_rfl hx).1]
    rw [(market le_rfl hx).1]
    simpa only [(market le_rfl hx).1] using (show (neutral.game 3).D.Best true ((neutral.game 3).D.y0 + (g 3).ρ x) ↔ (4-x)*x ≤ 3 from best le_rfl hx)
  have he : (neutral.game 3).AdmT x r ↔ (r = true ↔ (4-x)*x ≤ 3) := by
    cases r
    · rw [Game.admD_eq,hb]
      simp [show x ∈ Icc 0 (neutral.game 3).x0 from hx]
    · rw [Game.admR_eq,Game.Adm,hb]
      simp [show x ∈ Icc 0 (neutral.game 3).x0 from hx]
  have hz : ∀ y ∈ Icc (0:ℝ) 3, ∀ s, (neutral.game 3).pay η y s = 0 := by
    intro y hy s
    unfold Game.pay
    rw [(neutral_market hy).2]
    cases s <;> simp [Game.harm,Game.claim,World.game,World.claims,neutral]
  exact ⟨fun h => he.mp h.1,fun h => ⟨he.mpr h,fun y s hy => by rw [hz y hy.1,hz x hx]⟩⟩

/-- Both labels can coexist on the entire weight ray, with many quantities. -/
theorem interval_both (η : ℝ) :
    (∃ q p x z, neutral.OptT η q p x z true) ∧ (∃ q p x z, neutral.OptT η q p x z false) ∧
    (neutral.game 3).OptT η 0 true ∧ (neutral.game 3).OptT η 3 true := by
  have a : (neutral.game 3).OptT η 0 true := (neutral_opt η (by norm_num) _).2 (by norm_num)
  have b : (neutral.game 3).OptT η 3 true := (neutral_opt η (by norm_num) _).2 (by norm_num)
  have c : (neutral.game 3).OptT η 2 false := (neutral_opt η (by norm_num) _).2 (by norm_num)
  exact ⟨(World.outT_iff neutral_regular _ _).mpr ⟨0,a⟩,
    (World.outT_iff neutral_regular _ _).mpr ⟨2,c⟩,a,b⟩

/-- A sole label need not determine even the export quantity. -/
theorem sole_many {η : ℝ} (he : 1 < η) :
    (economy 3).OnlyT η false ∧ ∀ x ∈ Ioo (1:ℝ) 3, (g 3).OptT η x false := by
  have hp := opts (b:=3) le_rfl (by norm_num) (show 0 ≤ η by linarith)
  refine ⟨(World.onlyT_iff (regular le_rfl) _ _).mpr
    ⟨hp.2.mpr he.le, fun h => not_le.mpr he (hp.1.mp h)⟩,?_⟩
  intro x hx
  have h : x ∈ Icc (0:ℝ) 3 := ⟨by linarith [hx.1],hx.2.le⟩
  have a : (g 3).AdmT x false := Game.admD_eq.mpr
    ⟨h,fun hh => not_lt.mpr ((best le_rfl h).mp hh) (by
      nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)])⟩
  obtain ⟨y,k⟩ := hp.2.mpr he.le
  refine ⟨a,fun z r hr => (k.2 _ _ hr).trans ?_⟩
  rw [(payoff le_rfl k.1.1 η).2,(payoff le_rfl h η).2]
end QR01.WeakFree
