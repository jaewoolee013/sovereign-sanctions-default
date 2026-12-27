import QR02OilFiscal
import QR02SwitchSlope

/-!
Partial ownership and revenue sharing: the secular comparison of marginal
surplus and funding is independent of the quadratic coefficient of funding.
Consequently the three-change upper bound for both tie rules survives even
when the price-taking projection or revenue concavity fails.
-/
noncomputable section
open QR01 Set
namespace QR02.Oil
variable (w : QR02.Oil) (s : Shares) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)

def shared : Game := ⟨w.xf, w.cash s, w.surplus, D, G, L⟩

lemma shared_full : w.shared full D G L = w.game D G L := by
  unfold shared game
  rw [cash_full]

theorem shared_regular (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L) :
    (w.shared s D G L).Regular := by
  refine ⟨hd,w.xf_pos.le,?_,fun _ hx => w.cash_nonneg s hx,
    w.surplus_strictMono.monotoneOn,hg,hl⟩
  change ContinuousOn (w.cash s) (Icc 0 w.xf)
  unfold cash poly
  fun_prop

theorem shared_shape_iff : (w.shared s D G L).Shape ↔ s.h ≤ 0 := by
  constructor
  · intro h
    exact (quadratic_concave w.xf_pos _ _).mp h.ρ_conc
  · intro h
    exact ⟨(quadratic_concave w.xf_pos _ _).mpr h,(w.game_shape D G L).S_conv⟩

theorem cash_strict_iff :
    StrictMonoOn (w.cash s) (Icc 0 w.xf) ↔ 0 < w.k s ∧ 0 ≤ w.k s+2*s.h*w.xf := by
  constructor
  · intro hm
    have hk : 0 < w.k s := by
      by_contra! hn
      obtain ⟨ht,hu⟩ := (w.k_zero_iff s).mp (le_antisymm hn (w.k_nonneg s))
      have hc := hm ⟨le_rfl,w.xf_pos.le⟩ ⟨w.xf_pos.le,le_rfl⟩ w.xf_pos
      simp [cash,poly,k,Shares.h,ht,hu] at hc
    refine ⟨hk,?_⟩
    rcases le_total s.h 0 with hh|hh
    · exact (quadratic_end w.xf_pos _ _ hh).mp
        (fun _ hx => hm.monotoneOn hx ⟨w.xf_pos.le,le_rfl⟩ hx.2)
    · exact add_nonneg hk.le (mul_nonneg (mul_nonneg (by norm_num) hh) w.xf_pos.le)
  · rintro ⟨hk,hf⟩ x hx y hy hxy
    have hm : 0 < w.k s+s.h*(x+y) := by
      rcases le_or_gt 0 s.h with hh|hh
      · exact add_pos_of_pos_of_nonneg hk (mul_nonneg hh (add_nonneg hx.1 hy.1))
      · have he : x+y < 2*w.xf := by linarith [hy.2]
        linarith [mul_lt_mul_of_neg_left he hh]
    unfold cash poly
    linarith [mul_pos (sub_pos.mpr hxy) hm]

theorem slope_identity (a b c d : ℝ) :
    (w.surplus d-w.surplus c)*(w.cash s b-w.cash s a) -
      (w.surplus b-w.surplus a)*(w.cash s d-w.cash s c) =
        w.θ/2*w.k s*(b-a)*(d-c)*((c+d)-(a+b)) := by
  unfold surplus cash poly
  ring

theorem shared_rising_iff :
    (w.shared s D G L).Rising ↔ 0 < w.k s ∧ 0 ≤ w.k s+2*s.h*w.xf := by
  rw [←w.cash_strict_iff]
  constructor
  · exact fun h => h.ρ_mono
  · intro hm
    refine ⟨hm,?_⟩
    intro a _ b _ c _ d _ hab hcd hac hbd
    change (w.surplus b-w.surplus a)*(w.cash s d-w.cash s c) ≤
      (w.surplus d-w.surplus c)*(w.cash s b-w.cash s a)
    apply sub_nonneg.mp
    rw [slope_identity]
    have hθ := w.hθ
    have hk := w.k_nonneg s
    have h1 := sub_pos.mpr hab
    have h2 := sub_pos.mpr hcd
    have h3 := sub_nonneg.mpr (add_le_add hac hbd)
    positivity

theorem shared_not_falling : ¬ (w.shared s D G L).Falling := by
  intro h
  have hk := ((w.cash_strict_iff s).mp h.ρ_mono).1
  have he := w.xf_pos
  have hθ := w.hθ
  have hf : w.xf/2 ∈ Icc 0 w.xf := ⟨by linarith,by linarith⟩
  have h0 : (0:ℝ) ∈ Icc 0 w.xf := ⟨le_rfl,he.le⟩
  have h1 : w.xf ∈ Icc 0 w.xf := ⟨he.le,le_rfl⟩
  have hc := h.slope _ h0 _ hf _ hf _ h1 (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hd := sub_nonpos.mpr hc
  change (w.surplus w.xf-w.surplus (w.xf/2))*(w.cash s (w.xf/2)-w.cash s 0) -
      (w.surplus (w.xf/2)-w.surplus 0)*(w.cash s w.xf-w.cash s (w.xf/2)) ≤ 0 at hd
  rw [slope_identity] at hd
  have h2 : 0 < w.xf/2-0 := by linarith
  have h3 : 0 < w.xf-w.xf/2 := by linarith
  have h4 : 0 < w.xf/2+w.xf-(0+w.xf/2) := by linarith
  exact not_lt.mpr hd (by positivity)

theorem shared_cover :
    (w.shared s D G L).Shape ∨ (w.shared s D G L).Rising := by
  rw [shared_shape_iff,shared_rising_iff]
  rcases le_or_gt s.h 0 with hh|hh
  · exact Or.inl hh
  have hk : 0 < w.k s := by
    by_contra! hn
    obtain ⟨ht,hu⟩ := (w.k_zero_iff s).mp (le_antisymm hn (w.k_nonneg s))
    simp [Shares.h,ht,hu] at hh
  have he := w.xf_pos
  exact Or.inr ⟨hk,by positivity⟩

theorem game_rising_iff :
    (w.game D G L).Rising ↔ 5*w.A ≤ 8*w.d := by
  rw [←shared_full,shared_rising_iff,←cash_strict_iff,cash_full,revenue_strict_iff]

theorem game_not_falling : ¬ (w.game D G L).Falling := by
  rw [←shared_full]
  exact w.shared_not_falling _ _ _ _

theorem profits_case :
    ¬ ConvexOn ℝ (Icc 0 w.xf) (w.imputed profitsOnly) ∧
    ¬ (w.shared profitsOnly D G L).Shape ∧ (w.shared profitsOnly D G L).Rising := by
  have hn : ¬ (w.shared profitsOnly D G L).Shape := by
    rw [shared_shape_iff]
    norm_num [Shares.h,profitsOnly]
  exact ⟨by rw [imputed_convex]; norm_num [Shares.h,profitsOnly],
    hn,(w.shared_cover profitsOnly D G L).resolve_left hn⟩

theorem shared_bound (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L)
    (hk : D.κ < D.φ0) (hf : ¬ D.Best true (D.y0 + w.cash s w.xf)) :
    let H := w.shared s D G L
    ¬ Changes H.Only 3 false ∧ ¬ Changes H.OnlyT 3 false ∧
      (∀ r, ¬ Changes H.Only 4 r) ∧ (∀ r, ¬ Changes H.OnlyT 4 r) := by
  let H := w.shared s D G L
  have hr := w.shared_regular s D G L hd hg hl
  have ha : ¬ Changes H.Only 3 false ∧ ¬ Changes H.OnlyT 3 false := by
    rcases w.shared_cover s D G L with h|h
    · exact ⟨Game.no_four_from_default hr h hk hf,Game.no_four_from_defaultT hr h hk hf⟩
    · exact ⟨(Game.rising hr h hk hf).1,(Game.risingT hr h hk hf).1⟩
  refine ⟨ha.1,ha.2,?_,?_⟩
  · intro r h
    cases r
    · exact ha.1 (h.mono (by decide))
    · exact ha.1 h.tail
  · intro r h
    cases r
    · exact ha.2 (h.mono (by decide))
    · exact ha.2 h.tail

end QR02.Oil
