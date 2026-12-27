import QR02ExistJump

/-! Countable upper bound on missing components, with no continuity of G.
A missing graph line has either the left-limit slope at a discontinuity
or the right-limit slope at the unique resource boundary. -/
noncomputable section
open Set
namespace QR01.Game

def leftLevel (g : Game) (w : ℝ) : ℝ := sSup (g.G '' Iio w)
def edgeLevel (g : Game) (x : ℝ) : ℝ :=
  sInf (g.G '' Ioi (g.D.war false (g.res x)))

def obstructions (g : Game) : Set ℝ :=
  g.leftLevel '' {w | ¬ContinuousAt g.G w} ∪ g.edgeLevel '' g.ET

variable {g : Game}

theorem levels_countable (h : g.Regular) : g.obstructions.Countable := by
  refine ((h.G_mono.countable_not_continuousAt).image g.leftLevel).union ?_
  apply Set.Subsingleton.countable
  rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩
  unfold edgeLevel
  rw [et_same_res h hx hy]

lemma level_left (h : g.Regular) {t : ℝ × ℝ} {r : Bool} (ht : t ∈ closure (g.PlotT r))
    {w : ℝ} (hl : t.2 < g.G w) (hu : ∀ z, z < w → g.G z ≤ t.2) :
    ¬ContinuousAt g.G w ∧ g.leftLevel w = t.2 := by
  constructor
  · intro hc
    have hw : w ∈ closure (Iio w) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
    exact not_le.mpr hl (ContinuousWithinAt.closure_le hw hc.continuousWithinAt
      continuousWithinAt_const hu)
  have hb : BddAbove (g.G '' Iio w) := by
    refine ⟨t.2,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact hu x hx
  refine le_antisymm (csSup_le ((show (Iio w).Nonempty from nonempty_Iio).image g.G) ?_) ?_
  · rintro z ⟨x,hx,rfl⟩
    exact hu x hx
  have hc : IsClosed ({p : ℝ × ℝ | p.2 ≤ g.leftLevel w} ∪ {p | g.G w ≤ p.2}) :=
    (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)
  have hs : g.PlotT r ⊆ {p : ℝ × ℝ | p.2 ≤ g.leftLevel w} ∪ {p | g.G w ≤ p.2} := by
    rintro p ⟨_,he⟩
    rcases lt_or_ge (g.D.war r (g.res p.1)) w with hw|hw
    · exact Or.inl (he.le.trans (le_csSup hb ⟨_,hw,rfl⟩))
    · exact Or.inr ((h.G_mono hw).trans he.ge)
  exact (closure_minimal hs hc ht).resolve_right hl.not_ge

lemma level_edge (h : g.Regular) {t : ℝ × ℝ} (ht : t ∈ closure (g.PlotT false))
    (hk : g.D.κ < g.D.φ0) (he : t.1 ∈ g.ET)
    (hu : ∀ z, g.D.war false (g.res t.1) < z → t.2 ≤ g.G z) :
    g.edgeLevel t.1 = t.2 := by
  let w := g.D.war false (g.res t.1)
  have hb : BddBelow (g.G '' Ioi w) := by
    refine ⟨t.2,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact hu x hx
  refine le_antisymm ?_ (le_csInf ((show (Ioi w).Nonempty from nonempty_Ioi).image g.G) ?_)
  · refine ContinuousWithinAt.closure_le ht continuousWithinAt_const
      continuous_snd.continuousWithinAt ?_
    rintro p ⟨hp,hg⟩
    have hw : w < g.D.war false (g.res p.1) :=
      sub_lt_sub_right (rd_strict_res h hk he.1 hp) _
    rw [hg]
    exact csInf_le hb ⟨_,hw,rfl⟩
  · rintro z ⟨x,hx,rfl⟩
    exact hu x hx

theorem level_of_gap (h : g.Regular) {t : ℝ × ℝ} {r : Bool} {η : ℝ} (he : 0 ≤ η)
    (ht : t ∈ closure (g.PlotT r)) (hg : g.PlotGap η r t) : t.2 ∈ g.obstructions := by
  rcases plot_obstruction h he ht hg with ⟨_,hl,hu⟩ | ⟨rfl,hk,hh,_,hu⟩
  · exact Or.inl ⟨_,level_left h ht hl hu⟩
  · exact Or.inr ⟨_,hh,level_edge h ht hk hh hu⟩

end QR01.Game
