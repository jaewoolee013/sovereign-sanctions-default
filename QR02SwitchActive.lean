import QR02SwitchNoDebt

/-!
An active importer, zero claims, weak damage. Free repayment can be
strict or tied. The best import quantity is 1/2 below price one and
zero above it, with all intermediate purchases possible at one.
-/
noncomputable section
open Set
namespace QR01.ActiveFree

def economy (b : ℝ) : World where
  B := fun z => min z (1/2)
  E := fun p => max (4-p) (8-5*p)
  C := fun _ => 0
  cap := 4
  D := (WeakFree.debt b).debtor
  G := fun t => max 0 (t-5)
  α := 0
  βh := 1/2

variable {b p z : ℝ}

lemma buys_lo (b : ℝ) (hp : 0 < p) (h : p < 1) (z : ℝ) :
    (economy b).Buys p z ↔ z = 1/2 := by
  constructor
  · intro ha
    have hm := ha.2 (1/2) (by norm_num)
    change min (1/2) (1/2) - p*(1/2) ≤ min z (1/2) - p*z at hm
    rw [min_self] at hm
    rcases lt_trichotomy z (1/2) with h'|he|h'
    · rw [min_eq_left h'.le] at hm
      nlinarith
    · exact he
    · rw [min_eq_right h'.le] at hm
      nlinarith
  · rintro rfl
    refine ⟨by norm_num,fun y _ => ?_⟩
    change min y (1/2) - p*y ≤ min (1/2) (1/2) - p*(1/2)
    rw [min_self]
    rcases le_total y (1/2) with hy|hy
    · rw [min_eq_left hy]; nlinarith
    · rw [min_eq_right hy]; nlinarith

lemma buys_hi (b : ℝ) (h : 1 < p) (z : ℝ) :
    (economy b).Buys p z ↔ z = 0 := by
  constructor
  · intro ha
    have hm := ha.2 0 le_rfl
    change min 0 (1/2) - p*0 ≤ min z (1/2) - p*z at hm
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2)] at hm
    have hv := min_le_left z (1/2)
    nlinarith [ha.1]
  · rintro rfl
    refine ⟨le_rfl,fun y hy => ?_⟩
    change min y (1/2) - p*y ≤ min 0 (1/2) - p*0
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [min_le_left y (1/2)]

lemma buys_at (b z : ℝ) : (economy b).Buys 1 z ↔ z ∈ Icc (0:ℝ) (1/2) := by
  constructor
  · intro ha
    have hm := ha.2 0 le_rfl
    change min 0 (1/2) - 1*0 ≤ min z (1/2) - 1*z at hm
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2)] at hm
    exact ⟨ha.1,by linarith [min_le_right z (1/2)]⟩
  · intro hz
    refine ⟨hz.1,fun y _ => ?_⟩
    change min y (1/2) - 1*y ≤ min z (1/2) - 1*z
    rw [min_eq_left hz.2]
    linarith [min_le_left y (1/2)]

lemma regular (hb : 18/5 ≤ b) : (economy b).Regular (9/10) 4 (1/2) := by
  refine ⟨Lin.debtor_regular (WeakFree.ok (by linarith : 3 ≤ b)),
    convexOn_const 0 (convex_Icc _ _),continuousOn_const,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p _ p' _ hlt
    change max (4-p') (8-5*p') < max (4-p) (8-5*p)
    exact max_lt (lt_of_lt_of_le (by linarith : 4-p' < 4-p) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith : 8-5*p' < 8-5*p) (le_max_right _ _))
  · refine ⟨by norm_num,by norm_num [economy],fun y hy => ?_,
      (buys_lo b (by norm_num : (0:ℝ)<9/10) (by norm_num) _).mpr rfl,by norm_num [economy]⟩
    have hh := hy.2.trans (min_le_left _ _)
    change y ≤ 4 at hh
    change 9/10*y-0 ≤ (9/10:ℝ)*4-0
    linarith
  · exact fun z hz => (buys_lo b (by norm_num : (0:ℝ)<9/10) (by norm_num) z).mp hz
  · intro p hp
    rcases lt_trichotomy p 1 with h|rfl|h
    · exact ⟨1/2,(buys_lo b hp h _).mpr rfl⟩
    · exact ⟨0,(buys_at b _).mpr ⟨le_rfl,by norm_num⟩⟩
    · exact ⟨0,(buys_hi b h _).mpr rfl⟩
  · intro x hx
    rcases lt_or_ge x 3 with hx'|hx'
    · have hh : 1 < 4-x := by linarith
      refine ⟨4-x,0,by linarith,(buys_hi b hh _).mpr rfl,?_⟩
      change 0 + max (4-(4-x)) (8-5*(4-x)) = x
      rw [max_eq_left (by linarith : 8-5*(4-x) ≤ 4-(4-x))]
      ring
    rcases le_or_gt x (7/2) with h|h
    · refine ⟨1,x-3,zero_lt_one,(buys_at b _).mpr ⟨by linarith,by linarith⟩,?_⟩
      norm_num [economy]
    · have hp : 0 < (17/2-x)/5 := by linarith [hx.2]
      refine ⟨(17/2-x)/5,1/2,hp,(buys_lo b hp (by linarith) _).mpr rfl,?_⟩
      change 1/2 + max (4-(17/2-x)/5) (8-5*((17/2-x)/5)) = x
      rw [max_eq_right (by linarith : 4-(17/2-x)/5 ≤ 8-5*((17/2-x)/5))]
      ring
  · exact fun _ _ h => max_le_max le_rfl (sub_le_sub h le_rfl)
  · simp [economy]
  · norm_num [economy,WeakFree.debt,Lin.debtor]

abbrev g (b : ℝ) := (economy b).game 4

lemma R_iff (hb : 18/5 ≤ b) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 4) :
    (g b).D.Best true ((g b).res x) ↔ (g b).ρ x ≤ b := by
  have hn := (World.game_regular (regular hb)).ρ_nonneg x hx
  change (WeakFree.debt b).debtor.Best true ((WeakFree.debt b).debtor.y0 + (g b).ρ x) ↔ _
  rw [Lin.best_iff (WeakFree.ok (by linarith)) hn]
  norm_num [WeakFree.debt]
  constructor <;> intro <;> linarith

lemma free_R (hb : 18/5 ≤ b) : (economy b).Free (9/10) 4 true := by
  change (WeakFree.debt b).debtor.Best true ((WeakFree.debt b).debtor.y0+(9/10*4-0))
  rw [Lin.best_iff (WeakFree.ok (by linarith)) (by norm_num : (0:ℝ) ≤ 9/10*4-0)]
  norm_num [WeakFree.debt]
  linarith

lemma D_exists (hb : 18/5 ≤ b) (hb' : b < 4) : (g b).AdmT 2 false := by
  have hx : (2:ℝ) ∈ Icc (0:ℝ) 4 := by norm_num
  have hp : (economy b).price 2 = 2 :=
    (World.price_unique (regular hb) hx (by norm_num : (0:ℝ) < 2)
      ((buys_hi b (by norm_num : (1:ℝ) < 2) 0).mpr rfl) (by norm_num [economy])).symm
  refine Game.admD_eq.mpr ⟨hx,fun h => ?_⟩
  have hc := (R_iff hb hx).mp h
  change (economy b).price 2 * 2 - 0 ≤ b at hc
  rw [hp] at hc; linarith

lemma D_value (hb : 18/5 ≤ b) {x : ℝ} (hd : (g b).AdmT x false) (η : ℝ) :
    (g b).pay η x false = 0 := by
  have hx : x ∈ Icc (0:ℝ) 4 := hd.1
  have hv : b < (g b).ρ x := not_le.mp (fun h => (Game.admD_eq.mp hd).2 ((R_iff hb hx).mpr h))
  obtain ⟨hp,hz,hx'⟩ := World.price_spec (regular hb) hx
  change (economy b).bought x + max (4-(economy b).price x) (8-5*(economy b).price x) = x at hx'
  change b < (economy b).price x * x - 0 at hv
  have hh : 1 < (economy b).price x := by
    rcases lt_trichotomy ((economy b).price x) 1 with h|h|h
    · rw [(buys_lo b hp h _).mp hz, max_eq_right (by linarith :
        4-(economy b).price x ≤ 8-5*(economy b).price x)] at hx'
      have h1 : (economy b).price x = (17/2-x)/5 := by linarith
      rw [h1] at hv
      nlinarith [hx.2]
    · rw [h] at hx' hv hz
      have h1 := ((buys_at b _).mp hz).2
      norm_num at hx' hv
      linarith
    · exact h
  have hzero := (buys_hi b hh _).mp hz
  rw [hzero, max_eq_left (by linarith : 8-5*(economy b).price x ≤ 4-(economy b).price x)] at hx'
  have h1 : (g b).ρ x ≤ 4 := by
    change (economy b).price x * x - 0 ≤ 4
    have hpx : (economy b).price x = 4-x := by linarith
    rw [hpx]; nlinarith [sq_nonneg (x-2)]
  have h2 : (g b).S x = 0 := by
    change min ((economy b).bought x) (1/2) - (economy b).price x * (economy b).bought x = 0
    rw [hzero]; norm_num
  have h3 : (g b).harm x false = 0 := by
    change max 0 (6+1+(g b).ρ x-6-5) = 0
    exact max_eq_left (by linarith)
  simp [Game.pay,Game.claim,h2,h3]

lemma free_S (hb : 18/5 ≤ b) : (g b).S 4 = 1/20 := by
  have hh := regular hb
  have hp := World.price_free hh
  have hb' := (World.price_spec hh (World.xf_mem hh)).2.1
  rw [hp] at hb'
  change min ((economy b).bought 4) (1/2) - (economy b).price 4 * (economy b).bought 4 = 1/20
  rw [hp,hh.free_unique _ hb']; norm_num

/-- At any weight an R-maximum exists. All feasible D pay zero,
    so comparing just these two values suffices. -/
lemma all_weights (hb : 18/5 ≤ b) (hb' : b < 4) (η : ℝ) : (g b).ExistsT η := by
  have hh := regular hb
  have reg := World.game_regular hh
  have hr : (g b).Adm 4 true := ⟨World.xf_mem hh,(World.free_iff hh true).mpr (free_R hb)⟩
  have hc : Continuous (g b).G := continuous_const.max (continuous_id.sub continuous_const)
  have hpay := Game.pay_cont reg (World.surplus_cont hh) hc η true
  obtain ⟨x,hx,hm⟩ := (Game.repay_compact reg).exists_isMaxOn ⟨4,hr⟩
    (hpay.mono (fun _ hy => hy.1))
  rcases le_total 0 ((g b).pay η x true) with h|h
  · refine ⟨true,x,Game.admR_eq.mpr hx,fun y r hy => ?_⟩
    cases r
    · rw [D_value hb hy]; exact h
    · exact hm (Game.admR_eq.mp hy)
  · have hd := D_exists hb hb'
    refine ⟨false,2,hd,fun y r hy => ?_⟩
    rw [D_value hb hd]
    cases r
    · exact (D_value hb hy _).le
    · exact (hm (Game.admR_eq.mp hy)).trans h

/-- L=0, positive free purchases, free tie at b=18/5 and free strict
    repayment for larger b. One switch with optimizers everywhere. -/
theorem sharp (hb : 18/5 ≤ b) (hb' : b < 4) :
    (economy b).Regular (9/10) 4 (1/2) ∧ (economy b).claims = 0 ∧
    (economy b).D.κ < (economy b).D.φ0 ∧ (economy b).Free (9/10) 4 true ∧
    ((economy b).Free (9/10) 4 false ↔ b=18/5) ∧ Continuous (economy b).G ∧
    (∀ η : ℝ, 0 ≤ η → ∃ s q p x z, (economy b).OptT η q p x z s) ∧
    Exactly (economy b).OnlyT 1 := by
  have hh := regular hb
  have hk : (economy b).D.κ < (economy b).D.φ0 := by
    norm_num [economy,WeakFree.debt,Lin.debtor]
  have hc : Continuous (economy b).G := continuous_const.max (continuous_id.sub continuous_const)
  have hL : (economy b).claims = 0 := by simp [World.claims,economy]
  refine ⟨hh,hL,hk,free_R hb,?_,hc,fun η _ =>
    (World.existsT_iff hh η).mpr (all_weights hb hb' η),
    exact_of_oriented (r := true) ?_ (World.noReturnT_freeRepay hh hk (free_R hb)).1⟩
  · change (WeakFree.debt b).debtor.Best false ((WeakFree.debt b).debtor.y0+(9/10*4-0)) ↔ _
    rw [Lin.best_iff (WeakFree.ok (by linarith)) (by norm_num : (0:ℝ) ≤ 9/10*4-0)]
    norm_num [WeakFree.debt]
    constructor <;> intro <;> linarith
  rw [World.changesT_iff hh]
  apply changes_one (a := 0) (b := 1) le_rfl zero_lt_one
  · have hr := Game.priority_zero_R (World.game_regular hh) ((World.free_iff hh true).mpr (free_R hb))
    refine ⟨hr,?_⟩
    rintro ⟨y,hy⟩
    have hf : (g b).AdmT 4 true := Game.admR_eq.mpr
      ⟨World.xf_mem hh,(World.free_iff hh true).mpr (free_R hb)⟩
    have h := hy.2 _ _ hf
    change (g b).pay 0 4 true ≤ (g b).pay 0 y false at h
    have he : (g b).L = 0 := hL
    rw [D_value hb hy.1] at h
    norm_num [Game.pay,Game.claim,free_S hb,he] at h
  · have hn : ¬(g b).OutT 1 true := by
      rintro ⟨x,hx⟩
      have h := hx.2 _ _ (D_exists hb hb')
      rw [D_value hb (D_exists hb hb')] at h
      have hs : (g b).S x ≤ 1/20 := (World.game_regular hh).S_mono hx.1.1
        (World.xf_mem hh) hx.1.1.2 |>.trans (free_S hb).le
      have hv : 0 ≤ (g b).ρ x := (World.game_regular hh).ρ_nonneg x hx.1.1
      have hd : 1 ≤ (g b).harm x true := by
        change 1 ≤ max 0 (6+1+(g b).ρ x-(6+ -5)-5)
        exact le_max_of_le_right (by linarith)
      have he : (g b).L = 0 := hL
      simp only [Game.pay,Game.claim,ite_true,he] at h
      linarith
    obtain ⟨s,hs⟩ := all_weights hb hb' 1
    cases s
    · exact ⟨hs,hn⟩
    · exact (hn hs).elim
end QR01.ActiveFree
