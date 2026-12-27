import QR02Fixed
import QR02OilExample

noncomputable section
open Set QR01
namespace QR02.Oil
namespace Lines
variable (p : Lines)

/-- A maximum at every nonnegative weight under priority, expressed
as a test on the two numbers δ and Q(z). -/
theorem no_gap_iff (L : ℝ) :
    (∀ t, p.z < t → p.Q t ≤ L) ↔ p.δ ≤ p.B ∧ p.Q p.z ≤ L := by
  constructor
  · intro h
    have hd : p.δ ≤ p.B := by
      by_contra! hn
      let t := max p.z ((L-p.a)/(p.δ-p.B))+1
      have ht : p.z < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      have hk : (L-p.a)/(p.δ-p.B) < t :=
        lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      have hh := (div_lt_iff₀ (sub_pos.mpr hn)).mp hk
      have e := h _ ht
      rw [p.right ht.le] at e
      linarith
    refine ⟨hd,?_⟩
    let y := p.z+1
    have hz : p.z < y := lt_add_one _
    rcases hd.lt_or_eq with hd'|hd'
    · by_contra! hq
      let t := (p.z + (p.a-L)/(p.B-p.δ))/2
      have hn : p.z < (p.a-L)/(p.B-p.δ) := by
        rw [p.right le_rfl] at hq
        rw [lt_div_iff₀ (sub_pos.mpr hd')]
        linarith
      have hzt : p.z < t := by unfold t; linarith
      have hta : t < (p.a-L)/(p.B-p.δ) := by unfold t; linarith
      have d := (lt_div_iff₀ (sub_pos.mpr hd')).mp hta
      have k := h _ hzt
      rw [p.right hzt.le] at k
      linarith
    · have k := h _ hz
      rw [p.right le_rfl,hd']
      rw [p.right hz.le,hd'] at k
      simpa using k
  · rintro ⟨hd,hz⟩ t ht
    apply le_trans _ hz
    rw [p.right ht.le,p.right le_rfl]
    exact add_le_add_right (mul_le_mul_of_nonpos_left ht.le (sub_nonpos.mpr hd)) _
end Lines

namespace Cut
variable {w : Oil} {D : Debtor} {b L t : ℝ} (c : w.Cut D b)

theorem fixed_exists (hL : 0 ≤ L) (ht : 0 ≤ t) (T : Bool) :
    (∃ r, w.out D id L T t r) ↔ (T = true → c.lines.z < t → c.lines.Q t ≤ L) := by
  rw [Bool.exists_bool, c.out_R hL ht, c.out_D hL ht]
  constructor
  · rintro (⟨_,he⟩|h) hT hz
    · exact absurd (he hT) (not_le.mpr hz)
    · exact h
  · intro h
    rcases le_or_gt (c.lines.Q t) L with hq|hq
    · exact Or.inr hq
    exact Or.inl ⟨hq.le,fun hT => le_of_not_gt fun hz => not_le.mpr hq (h hT hz)⟩

theorem fixed_total (hL : 0 ≤ L) :
    (∀ t, 0 ≤ t → ∀ T, ∃ r, w.out D id L T t r) ↔
      c.lines.δ ≤ c.lines.B ∧ c.lines.Q c.lines.z ≤ L := by
  rw [←c.lines.no_gap_iff L]
  constructor
  · intro h t ht
    have h0 := c.lines.hu.trans (c.lines.huz.trans ht).le
    exact (c.fixed_exists hL h0 true).mp (h t h0 true) rfl ht
  · intro h t ht T
    exact (c.fixed_exists hL ht T).mpr fun _ hz => h t hz

include c in
theorem gain_total (hL : 0 ≤ L)
    (h : Changes (w.only D id L true) 1 false)
    (k : ¬ Changes (w.only D id L false) 1 false) :
    ∀ t, 0 ≤ t → ∀ T, ∃ r, w.out D id L T t r := by
  obtain ⟨e,f,_⟩ := (c.fixed_priority_gain hL).mp ⟨h,k⟩
  exact (c.fixed_total hL).mpr ⟨e.le,f.le⟩
end Cut

namespace Gain
open QR02.Oil.Ex

/-- Same oil market as Ex. Set debt share 1/16, default cost 28,
current repayment cost 1 and threshold revenue 27. -/
def m : Lin := ⟨53/2,4,28,-27,1,27,30,1/2,1/16⟩

lemma ok : m.Ok := by constructor <;> norm_num [m]

lemma debt : m.α * (m.debtor.κ + (1/2)*m.debtor.B) = 1 := by
  norm_num [m,Lin.debtor]

theorem cut : w.Cut m.debtor 2 := by
  have h2 : (2:ℝ) ∈ Icc 0 w.xf := by rw [xf_eq]; constructor <;> norm_num
  refine ⟨Lin.debtor_regular ok,?_,?_,h2,?_,?_,?_⟩
  · norm_num [m,Lin.debtor]
  · rw [Lin.best_iff ok (w.revenue_positive w.xf_pos le_rfl).le,xf_eq,revenue_eq]
    norm_num [m]
  · rw [Lin.best_iff ok (w.revenue_nonneg h2),revenue_eq]
    norm_num [m]
  · rw [Lin.best_iff ok (w.revenue_nonneg h2),revenue_eq]
    norm_num [m]
  · intro x hx hr
    rw [Lin.best_iff ok (w.revenue_nonneg hx)] at hr
    apply (revenue_mono.le_iff_le hx h2).mp
    rw [revenue_eq 2]
    norm_num [m] at hr ⊢
    linarith

lemma constants : cut.lines.δ = 27 ∧ cut.lines.B = 27 ∧ cut.lines.J = 43 ∧
    cut.lines.a = 1 ∧ cut.lines.A = 4 ∧ cut.lines.z = 3/16 := by
  change m.debtor.φ0 - m.debtor.κ = 27 ∧ w.revenue 2 = 27 ∧
    w.revenue w.xf = 43 ∧ w.surplus 2 = 1 ∧ w.surplus w.xf = 4 ∧
    (w.surplus w.xf-w.surplus 2)/(w.revenue w.xf-w.revenue 2) = 3/16
  rw [xf_eq,revenue_eq,revenue_eq,surplus_eq,surplus_eq]
  norm_num [m,Lin.debtor]

lemma scores {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ cut.lines.Q t ∧ (cut.lines.Q t ≤ 1 ↔ 3/16 ≤ t) := by
  obtain ⟨hd,hB,hJ,ha,hA,hz⟩ := constants
  rcases lt_or_ge t cut.lines.z with h|h
  · rcases le_total t cut.lines.u with k|k
    · rw [cut.lines.left k,hd,hB,hJ,ha,hA]
      constructor
      · linarith
      · constructor <;> intro <;> linarith
    · rw [cut.lines.mid k h.le,hd,hJ,hA]
      constructor
      · linarith
      · constructor <;> intro <;> linarith
  · rw [cut.lines.right h,hd,hB,ha]
    constructor
    · linarith
    · constructor <;> intro <;> linarith

/-- Closed choice keeps D throughout. Under priority D disappears just
after the common tie. R is available on exactly the same ray under both. -/
theorem paths {t : ℝ} (ht : 0 ≤ t) (T : Bool) :
    (w.out m.debtor id 1 T t true ↔ 3/16 ≤ t) ∧
      (w.out m.debtor id 1 T t false ↔ (T = true → t ≤ 3/16)) := by
  rw [cut.out_R zero_le_one ht,cut.out_D zero_le_one ht,
    constants.2.2.2.2.2,and_iff_right (scores ht).1]
  exact ⟨(scores ht).2,Iff.rfl⟩

theorem example_gain :
    Changes (w.only m.debtor id 1 true) 1 false ∧
      ¬ Changes (w.only m.debtor id 1 false) 1 false ∧
      ∀ t, 0 ≤ t → ∀ T, ∃ r, w.out m.debtor id 1 T t r := by
  have hg : Changes (w.only m.debtor id 1 true) 1 false ∧
      ¬ Changes (w.only m.debtor id 1 false) 1 false := by
    rw [cut.fixed_priority_gain zero_le_one]
    obtain ⟨hd,hB,hJ,ha,hA,_⟩ := constants
    refine ⟨hd.trans hB.symm,?_,lt_of_lt_of_le ?_ (le_max_left _ _)⟩
    · rw [cut.lines.right le_rfl,hd,hB,ha]
      ring
    · rw [cut.lines.left cut.lines.hu,ha,hA]
      norm_num
  exact ⟨hg.1,hg.2,cut.gain_total zero_le_one hg.1 hg.2⟩


theorem exact_gain :
    Exactly (w.only m.debtor id 1 false) 0 ∧
    Exactly (w.only m.debtor id 1 true) 1 := by
  have no : ∀ T : Bool, ¬ Changes (w.only m.debtor id 1 T) 1 true := by
    intro T
    rintro ⟨η,inc,h0,h⟩
    have hR : w.only m.debtor id 1 T (η 0) true := by simpa using h 0 (by decide)
    have hD : w.only m.debtor id 1 T (η 1) false := by simpa using h 1 (by decide)
    have hs := inc 0 1 (by decide) (by decide)
    exact hD.2 ((paths (h0.trans hs.le) T).1.mpr
      (((paths h0 T).1.mp hR.1).trans hs.le))
  refine ⟨⟨⟨false,⟨fun _ => 0,?_,le_rfl,?_⟩⟩,?_⟩,
    exact_of_oriented example_gain.1 (no true)⟩
  · intros; omega
  · intro i hi
    have : i = 0 := by omega
    subst i
    rw [ite_eq_left (by decide)]
    exact ⟨(paths le_rfl false).2.mpr (by simp),
      fun h => absurd ((paths le_rfl false).1.mp h) (by norm_num)⟩
  · intro r
    cases r
    · exact example_gain.2.1
    · exact no false

end Gain

end QR02.Oil
