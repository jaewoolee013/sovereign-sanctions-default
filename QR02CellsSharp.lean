import QR02CellsWords

/-! Physical sharpness with the exact High and Low tests in all four cells. -/
open Set QR01
namespace QR02.Oil.Cells
open Ex

theorem physical (m : Oil) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)
    (u : Bool) (η q : ℝ) (t : Allocation) (r : Bool) :
    m.opt D G L u η q t r ↔ m.Equilibrium q t ∧
      admissible (m.game D G L) u t.x r ∧
      ∀ y s, admissible (m.game D G L) u y s →
        (m.game D G L).pay η y s ≤ (m.game D G L).pay η t.x r := by
  constructor
  · rintro ⟨hp,ho⟩
    obtain ⟨ha,hb⟩ := m.allocation_reduce D G L hp
    refine ⟨hp.1,ha,fun y s hy => ?_⟩
    have h := m.allocation_lift D G L hy
    have hw := ho _ _ _ h
    rw [hb η,(m.allocation_reduce D G L h).2 η] at hw
    exact hw
  · rintro ⟨ht,ha,ho⟩
    have hp : m.play D u q t r := by
      refine ⟨ht,?_⟩
      rw [(m.accounts ht).1]
      cases u <;> exact ha.2
    refine ⟨hp,fun q' t' s h => ?_⟩
    obtain ⟨hx,hy⟩ := m.allocation_reduce D G L h
    rw [hy η,(m.allocation_reduce D G L hp).2 η]
    exact ho _ _ hx

theorem physical_agree {m : Oil} {D : Debtor} {G : ℝ → ℝ} {L η : ℝ}
    (h : ∀ x r, (m.game D G L).Opt η x r ↔ (m.game D G L).OptT η x r)
    (q : ℝ) (t : Allocation) (r : Bool) :
    m.opt D G L false η q t r ↔ m.opt D G L true η q t r := by
  rw [physical,physical]
  exact and_congr_right fun _ => h _ _

structure Sharp (l : Lin) (G : ℝ → ℝ) (L : ℝ)
    (high low : Bool) (n : ℕ) (r : Bool) : Prop where
  debtor : l.debtor.Regular
  cost : l.debtor.κ < l.debtor.φ0
  free : ¬ l.debtor.Best true (l.debtor.y0+w.revenue w.xf)
  share : l.α ∈ Ioo (0:ℝ) 1
  claims : l.α*(l.debtor.κ + 1/2*l.debtor.B) = L
  positive : 0 < L
  strict : StrictMono G
  cont : Continuous G
  high_test : H l.debtor ↔ high = true
  low_test : K l.debtor ↔ low = true
  existence : ∀ η : ℝ, 0 ≤ η → ∀ u, ∃ s, w.out l.debtor G L u η s
  agreement : ∀ η : ℝ, 0 ≤ η → ∀ q t s,
    w.opt l.debtor G L false η q t s ↔ w.opt l.debtor G L true η q t s
  word : ∀ u, Changes (w.only l.debtor G L u) n r
  exact_count : ∀ u, Exactly (w.only l.debtor G L u) n

theorem Valid.sharp {b δ L : ℝ} (v : Valid b δ L) {h k : Bool} {n : ℕ} {r : Bool}
    (high : H (debt b δ L) ↔ h = true) (low : K (debt b δ L) ↔ k = true)
    (word : Changes (actual b δ L).Only n r)
    (upper : ∀ u, ¬ Changes (w.only (debt b δ L) (damage b) L u) n (!r)) :
    Sharp (loan b δ L) (damage b) L h k n r :=
  ⟨v.cut.debtor,v.cut.cost,v.cut.free,v.ownership.1,v.ownership.2,v.hl,
    strict b,cont b,high,low,v.exists_all,fun η he => physical_agree (v.all η he).2,
    v.both word,fun u => exact_of_oriented (v.both word u) (upper u)⟩

theorem sharpRDR : Sharp (loan 2 20 (31/10)) (damage 2) (31/10) false true 2 true := by
  have h : ¬ H (debt 2 20 (31/10)) := by rw [H,vRDR.high]; norm_num [revenue_eq]
  have k : K (debt 2 20 (31/10)) := by rw [K,vRDR.low]; norm_num [revenue_eq]
  exact vRDR.sharp (by simp [h]) (by simp [k]) wordRDR (fun u => (vRDR.bound u).2.1 k)

theorem sharpDRD : Sharp (loan 1 20 2) (damage 1) 2 true false 2 false := by
  have h : H (debt 1 20 2) := by rw [H,vDRD.high]; norm_num [revenue_eq]
  have k : ¬ K (debt 1 20 2) := by rw [K,vDRD.low]; norm_num [revenue_eq]
  exact vDRD.sharp (by simp [h]) (by simp [k]) wordDRD (fun u => (vDRD.bound u).1 h)

theorem sharpDR : Sharp (loan 2 10 2) (damage 2) 2 true true 1 false := by
  have h : H (debt 2 10 2) := by rw [H,vDR.high]; norm_num [revenue_eq]
  have k : K (debt 2 10 2) := by rw [K,vDR.low]; norm_num [revenue_eq]
  exact vDR.sharp (by simp [h]) (by simp [k]) wordDR (fun u => (vDR.bound u).2.2 h k)

theorem base_tests : ¬ H l.debtor ∧ ¬ K l.debtor := by
  have e : l.debtor.φ0-l.debtor.κ = 30 := by norm_num [l,Lin.debtor]
  have f : w.revenue w.xf = 43 := by norm_num [xf_eq,revenue_eq]
  unfold H K
  rw [e,f,add_sub_assoc,Lin.best_iff ok (show 0 ≤ (43:ℝ)-30 by norm_num),
    Lin.best_iff ok (show 0 ≤ (30:ℝ) by norm_num)]
  norm_num [l]

theorem sharpRDRD : Sharp l b (13/4) false false 3 true := by
  refine ⟨Lin.debtor_regular ok,sooner b,freeD b,by norm_num [l],claim,by norm_num,
    bent_strict,bent_cont,by simp [base_tests.1],by simp [base_tests.2],
    physical_sharp.2.1,?_,?_,?_⟩
  · intro η he
    exact physical_agree (fun _ _ => (bent_opt_iff he).symm)
  · intro u
    cases u
    · rw [only_original]; exact bent_changes
    · rw [only_priority]; exact bent_changesT
  · rw [←claim]
    exact physical_sharp.1

theorem all_four :
    Sharp l b (13/4) false false 3 true ∧
    Sharp (loan 2 20 (31/10)) (damage 2) (31/10) false true 2 true ∧
    Sharp (loan 1 20 2) (damage 1) 2 true false 2 false ∧
    Sharp (loan 2 10 2) (damage 2) 2 true true 1 false :=
  ⟨sharpRDRD,sharpRDR,sharpDRD,sharpDR⟩

end QR02.Oil.Cells
