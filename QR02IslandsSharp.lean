import QR02IslandsCount
import QR02IslandsInfinite

/-! Exact countability threshold in primitive markets under monotone damage. -/
noncomputable section
open Set
namespace QR01.Game

def levelRegion (g : Game) (v : ℝ) : Set ℝ :=
  {η | 0 ≤ η ∧ ∃ r t, t ∈ closure (g.PlotT r) ∧ t.2 = v ∧ g.PlotGap η r t}

variable {g : Game}

lemma shift_gap {r s : Bool} {t w : ℝ × ℝ}
    (he : t.2 = w.2)
    (hi : g.S t.1 + g.claim r ≤ g.S w.1 + g.claim s)
    {η : ℝ} (hg : g.PlotGap η r t) : g.PlotGap η s w := by
  intro y b hy
  apply (hg y b hy).trans_le
  unfold PlotPay
  rw [he]
  exact sub_le_sub hi le_rfl

lemma interpolate_gap {r : Bool} {t : ℝ × ℝ} {l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u)
    (gl : g.PlotGap l r t) (gu : g.PlotGap u r t) : g.PlotGap m r t := by
  intro y b hy
  exact QR02.Existence.affineGap hl hu (gl y b hy) (gu y b hy)

theorem interval_levelRegion (g : Game) (v : ℝ) : OrdConnected (g.levelRegion v) := by
  constructor
  rintro l ⟨hl,r,t,ht,et,gl⟩ u ⟨_,s,w,hw,ew,gu⟩ m ⟨a,b⟩
  refine ⟨hl.trans a,?_⟩
  rcases le_total (g.S t.1 + g.claim r) (g.S w.1 + g.claim s) with h|h
  · exact ⟨s,w,hw,ew,interpolate_gap a b (shift_gap (et.trans ew.symm) h gl) gu⟩
  · exact ⟨r,t,ht,et,interpolate_gap a b gl (shift_gap (ew.trans et.symm) h gu)⟩

theorem regions_subset (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) (v : ℝ) :
    g.levelRegion v ⊆ g.MissingT := by
  rintro η ⟨he,r,t,ht,_,hg⟩
  exact ⟨he,(no_optT_plot h hS η).mpr ⟨r,t,ht,hg⟩⟩

theorem regions_cover (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) :
    g.MissingT = ⋃ v ∈ g.obstructions, g.levelRegion v := by
  apply Subset.antisymm
  · rintro η ⟨he,hn⟩
    obtain ⟨r,t,ht,hg⟩ := (no_optT_plot h hS η).mp hn
    exact mem_iUnion₂.mpr ⟨t.2,level_of_gap h he ht hg,he,r,t,ht,rfl,hg⟩
  · exact iUnion₂_subset fun v _ => regions_subset h hS v

theorem components_countable (h : g.Regular) (hS : ContinuousOn g.S (Icc 0 g.x0)) :
    (connectedComponentIn g.MissingT '' g.MissingT).Countable := by
  let f := connectedComponentIn g.MissingT
  have hsub : f '' g.MissingT ⊆ ⋃ v ∈ g.obstructions, f '' g.levelRegion v := by
    rintro z ⟨η,he,rfl⟩
    rw [regions_cover h hS] at he
    obtain ⟨v,hv,hη⟩ := mem_iUnion₂.mp he
    exact mem_iUnion₂.mpr ⟨v,hv,η,hη,rfl⟩
  refine (Countable.biUnion (levels_countable h) ?_).mono hsub
  intro v _
  apply Set.Subsingleton.countable
  rintro x ⟨a,ha,rfl⟩ y ⟨b,hb,rfl⟩
  exact connectedComponentIn_eq
    ((g.interval_levelRegion v).isPreconnected.subset_connectedComponentIn ha
      (regions_subset h hS v) hb)

end QR01.Game

namespace QR01.World

variable {W : World} {pf xf zf : ℝ}

theorem countable_intervals (h : W.Regular pf xf zf) :
    ∃ V : Set ℝ, V.Countable ∧ (∀ v, OrdConnected ((game W xf).levelRegion v)) ∧
      W.MissingT = ⋃ v ∈ V, (game W xf).levelRegion v := by
  rw [missingT_reduce h]
  exact ⟨_,Game.levels_countable (game_regular h),Game.interval_levelRegion _,
    Game.regions_cover (game_regular h) (surplus_cont h)⟩

theorem components_countable (h : W.Regular pf xf zf) :
    (connectedComponentIn W.MissingT '' W.MissingT).Countable := by
  rw [missingT_reduce h]
  exact Game.components_countable (game_regular h) (surplus_cont h)

end QR01.World

namespace QR02.Islands
theorem countably_infinite :
    (connectedComponentIn market.MissingT '' market.MissingT).Countable ∧
    (connectedComponentIn market.MissingT '' market.MissingT).Infinite := by
  refine ⟨QR01.World.components_countable regular.1,infinite_components.2.mono ?_⟩
  rintro f ⟨n,rfl⟩
  obtain ⟨_,hab,_,_,_,hm,_⟩ := interlace n
  exact ⟨b n,hm (right_mem_Icc.mpr hab.le),rfl⟩
end QR02.Islands
