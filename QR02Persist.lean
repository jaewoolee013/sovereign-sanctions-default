import QR02SwitchFree

namespace QR01
open Set
namespace World
variable {W : World} {pf xf zf : ℝ} (h : W.Regular pf xf zf)
    (hk : W.D.κ < W.D.φ0) (hf : W.Free pf xf true)
include h hk hf

/-- At positive weight an actual D winner has the minimum possible intercept.
It remains optimal forever, even when damage has jumps. -/
theorem persistent_default {η x : ℝ} (he : 0 < η) (hx : (W.game xf).OptT η x false)
    {v : ℝ} (hv : η ≤ v) : (W.game xf).OptT v x false ∧
    ∀ y r, (W.game xf).OptT v y r → (W.game xf).OptT η y r := by
  let g := W.game xf
  have hxp := priority_D_zero_purchase h hk hf he.le hx
  have hm : ∀ y r, g.AdmT y r → g.harm x false ≤ g.harm y r := by
    intro y r hy
    have hs : g.S x ≤ g.S y := by
      change W.B (W.bought x) - W.price x * W.bought x ≤
        W.B (W.bought y) - W.price y * W.bought y
      rw [hxp,mul_zero,sub_zero]
      simpa only [mul_zero,sub_zero] using (price_spec h hy.1).2.1.2 0 le_rfl
    have hc : g.claim false ≤ g.claim r := by
      cases r
      · exact le_rfl
      · exact (game_regular h).L_nonneg
    have hg : g.pay η y r ≤ g.pay η x false := hx.2 _ _ hy
    unfold Game.pay at hg
    exact le_of_mul_le_mul_left (by linarith : η*g.harm x false ≤ η*g.harm y r) he
  have hp : ∀ y r, g.AdmT y r →
      g.pay η x false - g.pay η y r ≤ g.pay v x false - g.pay v y r := by
    intro y r hy
    unfold Game.pay
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hm y r hy))]
  refine ⟨⟨hx.1, fun y r hy => ?_⟩, fun y r hy => ⟨hy.1,fun z s hz => (hx.2 _ _ hz).trans ?_⟩⟩
  · exact sub_nonneg.mp ((sub_nonneg.mpr (hx.2 _ _ hy)).trans (hp y r hy))
  · exact sub_nonpos.mp ((hp y r hy.1).trans (sub_nonpos.mpr (hy.2 _ _ hx.1)))

theorem persistent_only {η v : ℝ} (he : 0 < η) (ho : W.OnlyT η false)
    (hv : η ≤ v) : W.OnlyT v false := by
  rw [onlyT_iff h] at ho ⊢
  obtain ⟨⟨x,hx⟩,no⟩ := ho
  obtain ⟨hi,ht⟩ := persistent_default h hk hf he hx hv
  exact ⟨⟨x,hi⟩,fun ⟨y,hy⟩ => no ⟨y,ht y _ hy⟩⟩
end World
end QR01
