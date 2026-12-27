import QR02Spec
import QR01Main
open Set
namespace QR01.World
variable {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
include h

lemma playT_reduce {q p x z : ℝ} {r : Bool} (hp : W.PlayT q p x z r) :
    (game W xf).AdmT x r ∧ ∀ η, W.welfare η p x z r = (game W xf).pay η x r := by
  obtain ⟨a, b⟩ := play_reduce h hp.1
  refine ⟨⟨a.1, ?_⟩, b⟩
  cases r
  · have hn := hp.2 rfl
    rw [price_unique h a.1 hp.1.market.price hp.1.market.buys hp.1.market.clear] at hn
    exact hn
  · exact a.2

lemma playT_of_admT {x : ℝ} {r : Bool} (ha : (game W xf).AdmT x r) :
    W.PlayT x (W.price x) x (W.bought x) r := by
  refine ⟨play_of_adm h (Game.admT_adm (game_regular h) ha), fun e => ?_⟩
  subst r
  exact ha.2

theorem outT_iff (η : ℝ) (r : Bool) :
    (∃ q p x z, W.OptT η q p x z r) ↔ (game W xf).OutT η r := by
  constructor
  · rintro ⟨q,p,x,z,ho⟩
    exact ⟨x,optT_reduce h ho⟩
  · rintro ⟨x,ha,hb⟩
    have p1 := playT_of_admT h ha
    refine ⟨x,_,x,_,p1,fun q' p' x' z' r' hp => ?_⟩
    obtain ⟨a,b⟩ := playT_reduce h hp
    rw [b η, (playT_reduce h p1).2 η]
    exact hb _ _ a

theorem onlyT_iff (η : ℝ) (r : Bool) : W.OnlyT η r ↔ (game W xf).OnlyT η r := by
  unfold OnlyT Game.OnlyT
  rw [outT_iff h, outT_iff h]

theorem changesT_iff (n : ℕ) (r : Bool) :
    Changes W.OnlyT n r ↔ Changes (game W xf).OnlyT n r := by
  simp only [Changes, onlyT_iff h]

theorem existsT_iff (η : ℝ) :
    (∃ r q p x z, W.OptT η q p x z r) ↔ (game W xf).ExistsT η := by
  simp only [Game.ExistsT, outT_iff h]
end QR01.World
