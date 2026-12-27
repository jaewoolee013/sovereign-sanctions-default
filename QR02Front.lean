import QR02SwitchFree
import QR02Exist
open Set
namespace QR01
namespace World
variable {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
include h

/-- Full correspondence transport. Applies also to the empty, singleton and
interval branches of World.classification (with r=true). -/
theorem front_transport (hk : W.D.φ0 ≤ W.D.κ) (hL : 0 < W.claims) {η : ℝ} (he : 0 ≤ η) (r : Bool) :
    ((∃ q p x z, W.OptT η q p x z r) ↔ W.Out η r) ∧
    (W.OnlyT η r ↔ W.Only η r) := by
  rw [outT_iff h, out_iff h, onlyT_iff h, only_iff h]
  refine ⟨?_,Game.priority_front_equiv (game_regular h) hk hL he r⟩
  exact exists_congr fun x => Game.tie_irrelevant (game_regular h) hk hL he x r

theorem front_exists (hk : W.D.φ0 ≤ W.D.κ) (hc : Continuous W.G) {η : ℝ} (he : 0 ≤ η) :
    ∃ r q p x z, W.OptT η q p x z r :=
  (existsT_iff h η).mpr (Game.existsT_front (game_regular h) (surplus_cont h) hc hk he)

theorem front_free_exact (hs : W.Strict) (hk : W.D.φ0 < W.D.κ) (hf : W.Free pf xf true) :
    (W.D.Best true (W.D.y0 + (W.D.κ-W.D.φ0)) ↔ ∀ η, 0 ≤ η → W.OnlyT η true) ∧
    (¬ W.D.Best true (W.D.y0 + (W.D.κ-W.D.φ0)) ↔
      ∃ t > 0, (∀ η, 0 ≤ η → η < t → W.OnlyT η true) ∧
        (∀ η, t < η → W.OnlyT η false) ∧
        (∃ q p x z, W.OptT t q p x z true) ∧ ∃ q p x z, W.OptT t q p x z false) := by
  obtain ⟨a,b⟩ := free_repay_exact h hs hk hf
  have e := fun {η} (he : 0 ≤ η) r => front_transport h hk.le hs.claims_pos he r
  refine ⟨a.trans (forall_congr' fun η => forall_congr' fun he => (e he true).2.symm),b.trans ?_⟩
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  exact and_congr (forall_congr' fun η => forall_congr' fun he =>
    forall_congr' fun _ => (e he true).2.symm)
    (and_congr (forall_congr' fun η => forall_congr' fun he =>
      (e (ht.trans he).le false).2.symm)
      (and_congr (e ht.le true).1.symm (e ht.le false).1.symm))

theorem front_once (hs : W.Strict) (hk : W.D.φ0 < W.D.κ) (hf : W.Free pf xf true)
    (hn : ¬ W.D.Best true (W.D.y0 + (W.D.κ-W.D.φ0))) :
    Exactly W.OnlyT 1 := by
  obtain ⟨t,ht,ha,hb,-⟩ := (front_free_exact h hs hk hf).2.mp hn
  have hz := ha 0 le_rfl ht
  have hu := hb (t+1) (by linarith)
  exact exact_of_oriented (changes_one (r:=true) le_rfl (by linarith : 0 < t+1) hz hu)
    ((priority_bounds h).1 hk hf).1

end World
namespace Lin

theorem front_strict_R :
    mid.world.Free 2 2 true ∧ ¬ mid.world.Free 2 2 false ∧ Exactly mid.world.OnlyT 1 := by
  have hs : mid.world.Strict := ⟨strictMono_id,continuous_id,by norm_num [World.claims,world,debtor,mid]⟩
  have hf := (free_iff_lin mid_ok true).mpr (by norm_num [mid])
  have hn := mt (free_iff_lin mid_ok false).mp (by norm_num [mid])
  have e : mid.A-mid.cap = 2 := by norm_num [mid]
  rw [e] at hf hn
  refine ⟨hf,hn,World.front_once pattern_mid.1 hs (by norm_num [world,debtor,mid]) hf ?_⟩
  exact mt (best_iff mid_ok (v:=mid.debtor.κ-mid.debtor.φ0) (by norm_num [debtor,mid]) true).mp
    (by norm_num [debtor,mid])

noncomputable def frontTie : Lin := {mid with cap := 5/2}
lemma frontTie_ok : frontTie.Ok := by constructor <;> norm_num [frontTie,mid]

theorem front_free_tie :
    frontTie.world.Regular (frontTie.A-frontTie.cap) frontTie.cap 1 ∧
    frontTie.world.Free (frontTie.A-frontTie.cap) frontTie.cap true ∧
    frontTie.world.Free (frontTie.A-frontTie.cap) frontTie.cap false ∧
    Exactly frontTie.world.OnlyT 1 := by
  have hs : frontTie.world.Strict := ⟨strictMono_id,continuous_id,
    by norm_num [World.claims,world,debtor,frontTie,mid]⟩
  have hf := (free_iff_lin frontTie_ok true).mpr (by norm_num [frontTie,mid])
  have hd := (free_iff_lin frontTie_ok false).mpr (by norm_num [frontTie,mid])
  refine ⟨world_regular frontTie_ok,hf,hd,World.front_once (world_regular frontTie_ok) hs
    (by norm_num [world,debtor,frontTie,mid]) hf ?_⟩
  exact mt (best_iff frontTie_ok (v:=frontTie.debtor.κ-frontTie.debtor.φ0)
    (by norm_num [debtor,frontTie,mid]) true).mp (by norm_num [debtor,frontTie,mid])

theorem front_strict_D :
    ¬ (front (1/11)).world.Free 1 3 true ∧ Exactly (front (1/11)).world.OnlyT 2 := by
  let l := front (1/11)
  obtain ⟨reg,a,b,c⟩ := pattern_DRD
  have hf : ¬ l.world.Free 1 3 true := by
    have h := mt (free_iff_lin (front_ok (α:=1/11) (by norm_num)) true).mp (by norm_num [front])
    norm_num [front] at h
    exact h
  have hk : l.world.D.φ0 < l.world.D.κ := by norm_num [l,world,debtor,front]
  have hl : 0 < l.world.claims := by norm_num [l,World.claims,world,debtor,front]
  have e := fun {η} (he : 0 ≤ η) r => (World.front_transport reg hk.le hl he r).2
  refine ⟨hf,exact_of_oriented (r:=false) ?_ ((World.priority_bounds reg).2.1 hk hf).1⟩
  exact changes_two (r:=false) (a:=0) (b:=1) (c:=2) le_rfl (by norm_num) (by norm_num)
    ((e le_rfl false).mpr (a 0 le_rfl (by norm_num)))
    ((e (by norm_num : (0:ℝ) ≤ 1) true).mpr (b 1 (by norm_num) (by norm_num)))
    ((e (by norm_num : (0:ℝ) ≤ 2) false).mpr (c 2 (by norm_num)))
end Lin
end QR01
