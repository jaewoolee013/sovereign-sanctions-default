import QR02SwitchBase
open Set
namespace QR01.Game
variable {g : Game}

/-- A positive lower slope of oil surplus per revenue immediately above
    the reply threshold. No condition on the shape away from it. -/
def EdgeRise (g : Game) : Prop :=
  ∀ x, g.Adm x false → g.Adm x true →
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ Icc 0 g.x0, g.ρ x < g.ρ y ∧ g.ρ y < g.ρ x + ε ∧
        g.ρ y - g.ρ x ≤ K * (g.S y - g.S x)

theorem edgeRise_of_slope (h : g.Regular) (hκ : g.D.κ < g.D.φ0)
    (hf : ¬g.D.Best true (g.res g.x0)) {K : ℝ} (hK : 0 < K)
    (hs : ∀ x ∈ Icc 0 g.x0, ∀ y ∈ Icc 0 g.x0, x ≤ y →
      g.ρ y - g.ρ x ≤ K * (g.S y - g.S x)) : g.EdgeRise := by
  intro x _ hx
  have hr : g.D.now (!false) < g.D.now false := by simpa [Debtor.now] using hκ
  have hD := (adm_other h (r := true) (mem_x0 h) hf).2
  have hlt : g.ρ x < g.ρ g.x0 := by
    rcases lt_trichotomy (g.ρ x) (g.ρ g.x0) with hlt|he|hlt
    · exact hlt
    · exact (hf (by unfold res; rw [← he]; exact hx.2)).elim
    · exact ((Debtor.best_strict h.debtor hr hD (show g.res g.x0 < g.res x by
        unfold res; linarith)).2 hx.2).elim
  refine ⟨K,hK,fun ε hε => ?_⟩
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hlt (lt_add_of_pos_right (g.ρ x) hε))
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1.2
    (h.ρ_cont.mono (Icc_subset_Icc_left hx.1.1)) (show z ∈ Icc (g.ρ x) (g.ρ g.x0) from
    ⟨hz.le,(lt_min_iff.mp hz').1.le⟩)
  have hy' : y ∈ Icc 0 g.x0 := ⟨hx.1.1.trans hy.1,hy.2⟩
  exact ⟨y,hy',by rwa [he],by rw [he]; exact (lt_min_iff.mp hz').2,hs x hx.1 y hy' hy.1⟩
end QR01.Game
