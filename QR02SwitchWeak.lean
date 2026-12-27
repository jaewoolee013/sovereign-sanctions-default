import QR02SwitchSharp
/-!
# Weak damage, free repayment, and low free revenue

A price-sensitive residual market and a sanctioning country that
purchases zero. No lower bound on purchases is in World.Regular.
This is a sharpness construction, not a calibration. 
-/
noncomputable section
open Set
namespace QR01

namespace WeakFree

def debt (b : ℝ) : Lin := ⟨4,3,6,-5,1,b,4,1/2,1/3⟩

def economy (b : ℝ) : World where
  B := fun _ => 0
  E := fun p => 4-p
  C := fun _ => 0
  cap := 3
  D := (debt b).debtor
  G := fun t => max 0 (t-5)
  α := 1/3
  βh := 1/2

variable {b : ℝ}

lemma ok (hb : 3 ≤ b) : (debt b).Ok := by
  constructor <;> norm_num [debt] <;> linarith

lemma buys (b : ℝ) {p : ℝ} (hp : 0 < p) (z : ℝ) :
    (economy b).Buys p z ↔ z = 0 := by
  constructor
  · rintro ⟨hz,hm⟩
    have hh := hm 0 le_rfl
    change 0-p*0 ≤ 0-p*z at hh
    exact le_antisymm (le_of_mul_le_mul_left (by linarith : p*z ≤ p*0) hp) hz
  · rintro rfl
    exact ⟨le_rfl,fun y hy => by
      change 0-p*y ≤ 0-p*0
      linarith [mul_nonneg hp.le hy]⟩

lemma regular (hb : 3 ≤ b) : (economy b).Regular 1 3 0 := by
  refine ⟨Lin.debtor_regular (ok hb),convexOn_const 0 (convex_Icc _ _),
    continuousOn_const,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p _ p' _ hlt
    change 4-p' < 4-p
    linarith
  · refine ⟨zero_lt_one,by norm_num [economy],fun y hy => ?_,
      (buys b zero_lt_one 0).mpr rfl,by norm_num [economy]⟩
    change 1*y-0 ≤ (1:ℝ)*3-0
    have h := hy.2.trans (min_le_left _ _)
    change y ≤ 3 at h
    linarith
  · exact fun z hz => (buys b zero_lt_one z).mp hz
  · exact fun p hp => ⟨0,(buys b hp 0).mpr rfl⟩
  · intro x hx
    have hp : 0 < 4-x := by linarith [hx.2]
    exact ⟨4-x,0,hp,(buys b hp 0).mpr rfl,by change 0+(4-(4-x))=x; ring⟩
  · exact fun _ _ h => max_le_max le_rfl (sub_le_sub h le_rfl)
  · norm_num [economy]
  · norm_num [economy,debt,Lin.debtor]

abbrev g (b : ℝ) := (economy b).game 3

lemma market (hb : 3 ≤ b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) :
    (g b).ρ x = (4-x)*x ∧ (g b).S x = 0 := by
  have hp : 0 < 4-x := by linarith [hx.2]
  have hprice : (economy b).price x = 4-x :=
    (World.price_unique (regular hb) hx hp ((buys b hp 0).mpr rfl)
      (by change 0+(4-(4-x))=x; ring)).symm
  have hbuy := (World.price_spec (regular hb) hx).2.1
  rw [hprice] at hbuy
  have he := (buys b hp _).mp hbuy
  change (economy b).price x*x-0=(4-x)*x ∧ 0-(economy b).price x * (economy b).bought x=0
  rw [he,hprice]
  constructor <;> ring

lemma payoff (hb : 3 ≤ b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) (η : ℝ) :
    (g b).pay η x true = 1-η*(1+(4-x)*x) ∧ (g b).pay η x false = 0 := by
  have hn : 0 ≤ (4-x)*x := mul_nonneg (by linarith [hx.2]) hx.1
  obtain ⟨hr,hs⟩ := market hb hx
  unfold Game.pay Game.harm Game.claim Game.res Debtor.war
  rw [hr,hs]
  norm_num [g,World.game,World.claims,economy,debt,Lin.debtor,Debtor.now]
  simp only [max_def]
  split_ifs
  · exact ⟨Or.inl (by ring),Or.inr (by nlinarith [sq_nonneg (x-2)])⟩
  · linarith

lemma best (hb : 3 ≤ b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 3) :
    (g b).D.Best true ((g b).res x) ↔ (4-x)*x ≤ b := by
  have hn : 0 ≤ (4-x)*x := mul_nonneg (by linarith [hx.2]) hx.1
  unfold Game.res
  rw [(market hb hx).1]
  change (debt b).debtor.Best true ((debt b).debtor.y0 + (4-x)*x) ↔ _
  rw [Lin.best_iff (ok hb) hn]
  norm_num [debt]
  constructor <;> intro <;> linarith

lemma opts (hb : 3 ≤ b) (hb' : b < 4) {η : ℝ} (hη : 0 ≤ η) :
    ((g b).OutT η true ↔ η ≤ 1) ∧ ((g b).OutT η false ↔ 1 ≤ η) := by
  have hr : (g b).AdmT 0 true := Game.admR_eq.mpr
    ⟨by norm_num [g,World.game],(best hb (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 3)).mpr (by linarith)⟩
  have hd : (g b).AdmT 2 false := Game.admD_eq.mpr
    ⟨by norm_num [g,World.game],fun h => by
      have := (best hb (by norm_num : (2:ℝ) ∈ Icc (0:ℝ) 3)).mp h
      linarith⟩
  have pr : (g b).pay η 0 true = 1-η := by
    rw [(payoff hb hr.1 η).1]; ring
  have pd := (payoff hb hd.1 η).2
  have bound : ∀ x, x ∈ Icc (0:ℝ) 3 → (g b).pay η x true ≤ 1-η := by
    intro x hx
    rw [(payoff hb hx η).1]
    linarith [mul_nonneg hη (mul_nonneg (show 0 ≤ 4-x by linarith [hx.2]) hx.1)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨x,hx⟩
    linarith [hx.2 _ _ hd,bound x hx.1.1]
  · intro he
    refine ⟨0,hr,fun y s hy => ?_⟩
    rw [pr]
    cases s
    · rw [(payoff hb hy.1 η).2]; linarith
    · exact bound y hy.1
  · rintro ⟨x,hx⟩
    linarith [hx.2 _ _ hr,(payoff hb hx.1.1 η).2]
  · intro he
    refine ⟨2,hd,fun y s hy => ?_⟩
    rw [pd]
    cases s
    · exact (payoff hb hy.1 η).2.le
    · linarith [bound y hy.1]

/-- Vary b over [3,4). The same formula covers free indifference at 3
    and strict repayment above it. -/
theorem sharp (hb : 3 ≤ b) (hb' : b < 4) :
    (economy b).Regular 1 3 0 ∧ (economy b).D.κ < (economy b).D.φ0 ∧
    (economy b).Free 1 3 true ∧ ((economy b).Free 1 3 false ↔ b=3) ∧
    0 < (economy b).claims ∧ Continuous (economy b).G ∧
    (∀ η : ℝ, 0 ≤ η → ∃ s q p x z, (economy b).OptT η q p x z s) ∧
    (g b).BothT 1 ∧ Exactly (economy b).OnlyT 1 := by
  have hr := regular hb
  have hk : (economy b).D.κ < (economy b).D.φ0 := by norm_num [economy,debt,Lin.debtor]
  have hf : (economy b).Free 1 3 true := by
    apply (World.free_iff hr true).mp
    exact (best hb (by norm_num : (3:ℝ) ∈ Icc (0:ℝ) 3)).mpr (by linarith)
  refine ⟨hr,hk,hf,?_,by norm_num [World.claims,economy,debt,Lin.debtor],?_,?_,?_,?_⟩
  · change (debt b).debtor.Best false ((debt b).debtor.y0 + (1*3-0)) ↔ _
    rw [Lin.best_iff (ok hb) (by norm_num : (0:ℝ)≤1*3-0)]
    norm_num [debt]
    constructor <;> intro <;> linarith
  · exact continuous_const.max (continuous_id.sub continuous_const)
  · intro η hη
    rw [World.existsT_iff hr]
    obtain ⟨ha,hd⟩ := opts hb hb' hη
    rcases le_total η 1 with he|he
    · exact ⟨true,ha.mpr he⟩
    · exact ⟨false,hd.mpr he⟩
  · obtain ⟨ha,hd⟩ := opts hb hb' zero_le_one
    exact ⟨ha.mpr le_rfl,hd.mpr le_rfl⟩
  · refine exact_of_oriented (r := true) ?_ (World.noReturnT_freeRepay hr hk hf).1
    rw [World.changesT_iff hr]
    apply changes_one (a := 0) (b := 2) le_rfl (by norm_num)
    · obtain ⟨ha,hd⟩ := opts hb hb' (le_refl (0:ℝ))
      exact ⟨ha.mpr zero_le_one,fun h => (not_le.mpr zero_lt_one) (hd.mp h)⟩
    · obtain ⟨ha,hd⟩ := opts hb hb' (by norm_num : (0:ℝ) ≤ 2)
      exact ⟨hd.mpr (by norm_num),fun h => (by norm_num : ¬(2:ℝ)≤1) (ha.mp h)⟩

end WeakFree
end QR01
