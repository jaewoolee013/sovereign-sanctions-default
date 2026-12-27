import QR02Ownership
import QR02OilShares
import QR02OilPriority
import QR02Regression

noncomputable section
open Set QR01

namespace QR01.Game
variable {g : Game}

def hardCase (g : Game) : Prop := g.D.κ < g.D.φ0 ∧ ¬g.D.Best true (g.res g.x0)
def policy (g : Game) (u : Bool) := if u then g.OnlyT else g.Only

/-- Strictly increasing buyer surplus rules out any actual optimal default
in the free-repayment, high-default-cost branch under repayment priority. -/
theorem outside_bound (reg : g.Regular) (hs : StrictMonoOn g.S (Icc 0 g.x0))
    (hn : ¬g.hardCase) (u r : Bool) : ¬ Changes (g.policy u) 3 r := by
  have no : ∀ {O : ℝ → Bool → Prop} {s : Bool}, ¬ Changes O 2 s → ¬ Changes O 3 r := by
    intro O s h t
    by_cases e : r = s
    · subst r; exact h (t.mono (by decide))
    · have e' : (!r) = s := by cases r <;> cases s <;> simp_all
      exact h (e' ▸ t.tail)
  rcases lt_trichotomy g.D.φ0 g.D.κ with hk|hk|hk
  · have hr : g.D.now (!true) < g.D.now true := hk
    by_cases hf : g.D.Best true (g.res g.x0)
    · cases u
      · exact no (changes_no_return reg hr hf reg.L_nonneg).2
      · exact no (priority_front_R reg hk hf).2
    · cases u
      · exact no (changes_interval reg hr hf).1
      · exact no (priority_interval reg hk hf).1
  · cases u
    · change ¬ Changes g.Only 3 r
      rintro ⟨η,_,_,h⟩
      exact equal_costs reg hk.symm r (η:=η 0) (η':=η 1)
        (by simpa using h 0 (by decide)) (by simpa using h 1 (by decide))
    · exact fun h => priority_equal reg hk.symm r (h.mono (by decide))
  · have hf : g.D.Best true (g.res g.x0) := by
      by_contra hp
      exact hn ⟨hk,hp⟩
    cases u
    · by_cases hd : g.D.Best false (g.res g.x0)
      · exact no (Review.atTie reg hk hf hd)
      · exact no (changes_interval reg (r:=false) hk hd).1
    · apply no (s:=false) (O:=g.OnlyT)
      rintro ⟨η,_,he,h⟩
      have hh : g.OnlyT (η 0) false := by simpa using h 0 (by decide)
      obtain ⟨x,hx⟩ := hh.1
      exact tie_no_default reg hs hk hf he x hx
end QR01.Game

namespace QR02.Oil
variable (w : Oil) (s : Shares) (D : Debtor) (G : ℝ → ℝ) (L : ℝ)

/-- All parameters of the competitive partial-ownership market, both rules. -/
theorem all_shares_three (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L) (u : Bool) :
    ¬ Changes (w.shareOnly s D G L u) 3 false ∧
      ∀ r, ¬ Changes (w.shareOnly s D G L u) 4 r := by
  by_cases h : (w.shared s D G L).hardCase
  · apply w.share_physical_bound s D G L hd hg hl h.1 _ u
    rw [income_alloc]; exact h.2
  have b := Game.outside_bound (w.shared_regular s D G L hd hg hl) w.surplus_strictMono h u
  rw [share_only_eq]
  exact ⟨b false,fun r t => b r (t.mono (by decide))⟩

theorem full_three (hd : D.Regular) (hg : Monotone G) (hl : 0 ≤ L) (u : Bool) :
    ¬ Changes (w.only D G L u) 3 false ∧
      ∀ r, ¬ Changes (w.only D G L u) 4 r := by
  have k := w.all_shares_three full D G L hd hg hl u
  rw [share_only_eq,shared_full] at k
  cases u
  · rw [only_original]; exact k
  · rw [only_priority]; exact k

theorem full_linear_two (hd : D.Regular) (hl : 0 ≤ L) (r : Bool) :
    ¬ Changes (w.only D id L true) 3 r := by
  have reg := w.game_regular hd monotone_id hl
  by_cases h : (w.game D id L).hardCase
  · by_cases he : ∃ x, (w.game D id L).Adm x true
    · obtain ⟨x,hx⟩ := he
      obtain ⟨b,c⟩ := make_cut (w:=w) hd h.1 h.2 ⟨x,hx.1,hx.2⟩
      exact (c.two_linear hl).2 r
    · rw [only_priority]
      rintro ⟨η,_,_,e⟩
      have h0 := (e 0 (by decide)).1
      have h1 := (e 1 (by decide)).1
      rw [ite_eq_left (by decide)] at h0
      rw [ite_eq_right (by decide)] at h1
      cases r
      · obtain ⟨x,hx⟩ := h1
        exact he ⟨x,hx.1⟩
      · obtain ⟨x,hx⟩ := h0
        exact he ⟨x,hx.1⟩
  · rw [only_priority]; exact Game.outside_bound reg w.surplus_strictMono h true r

end QR02.Oil
namespace QR02.Oil.Ex
theorem physical_sharp :
    (∀ u, Exactly (w.only l.debtor b (l.α*(l.debtor.κ+1/2*l.debtor.B)) u) 3) ∧
    (∀ η : ℝ, 0 ≤ η → ∀ u, ∃ r, w.out l.debtor b (13/4) u η r) ∧
    Exactly (w.only l.debtor id (13/4) false) 3 ∧
    Exactly (w.only l.debtor id (13/4) true) 2 ∧
    (∀ η : ℝ, 0 ≤ η → ((∃ r, w.out l.debtor id (13/4) true η r) ↔ η ≤ 3/4)) := by
  rw [claim,only_original,only_priority]
  refine ⟨?_,?_,linear_exact,linear_exactT,?_⟩
  · intro u
    cases u
    · rw [only_original]; exact bent_exact
    · rw [only_priority]; exact bent_exactT
  · intro η he u
    obtain ⟨r,x,hx⟩ := bent_exists he
    refine ⟨r,?_⟩
    cases u
    · rw [out_original]; exact ⟨x,priority_to_optimistic bent_strict.monotone bent_cont he hx⟩
    · rw [out_priority]; exact ⟨x,hx⟩
  · intro η he
    simp only [out_priority]; exact linear_exists_iff he
end QR02.Oil.Ex
