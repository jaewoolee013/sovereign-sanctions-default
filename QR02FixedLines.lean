import QR02Ownership

/-! A fixed ownership pair. Work in original, unscaled payoff and weight units. -/
noncomputable section
open Set QR01
namespace QR02.Oil

/-- Two export quantities, two labels and one common utility origin.
Here a and A are surpluses at b and X. B and J are associated revenues. -/
structure Lines where
  a : ℝ
  A : ℝ
  B : ℝ
  J : ℝ
  δ : ℝ
  u : ℝ
  z : ℝ
  hu : 0 ≤ u
  huz : u < z
  hB : 0 ≤ B
  hJ : B < J
  ea : u*B = a
  ez : z*(J-B) = A-a

namespace Lines
variable (p : Lines)

def Q (t : ℝ) : ℝ :=
  p.δ*t + max (p.a - p.B*t) (p.A - p.J*t) - max 0 (p.a-p.B*t)

def U : ℝ := max (p.Q 0) (p.Q p.u)

def winsD (T : Bool) (L t : ℝ) : Prop := L < p.Q t ∧ (T = true → t ≤ p.z)

def winsR (T : Bool) (L t : ℝ) : Prop :=
  p.Q t < L ∨ (T = true ∧ p.z < t ∧ p.Q t = L)

def threshold (T : Bool) (L : ℝ) : Prop :=
  p.δ < p.J ∧ L < p.U ∧
    (p.δ < p.B ∨ p.Q p.z < L ∨ (T = true ∧ p.δ = p.B ∧ p.Q p.z = L))

lemma db_le (t : ℝ) : p.a-p.B*t ≤ p.A-p.J*t ↔ t ≤ p.z := by
  conv => rhs; rw [← mul_le_mul_iff_left₀ (sub_pos.mpr p.hJ), p.ez]
  constructor <;> intro <;> linarith

lemma left {t : ℝ} (h : t ≤ p.u) :
    p.Q t = p.A-p.a + (p.δ-p.J+p.B)*t := by
  have hr : 0 ≤ p.a-p.B*t := by linarith [mul_le_mul_of_nonneg_right h p.hB,p.ea]
  unfold Q
  rw [max_eq_right ((p.db_le t).mpr (h.trans p.huz.le)),max_eq_right hr]
  ring

lemma mid {t : ℝ} (h : p.u ≤ t) (k : t ≤ p.z) :
    p.Q t = p.A + (p.δ-p.J)*t := by
  have hr : p.a-p.B*t ≤ 0 := by linarith [mul_le_mul_of_nonneg_right h p.hB,p.ea]
  unfold Q
  rw [max_eq_right ((p.db_le t).mpr k),max_eq_left hr]
  ring

lemma right {t : ℝ} (k : p.z ≤ t) :
    p.Q t = p.a + (p.δ-p.B)*t := by
  have hr : p.a-p.B*t ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right (p.huz.le.trans k) p.hB,p.ea]
  have hd : p.A-p.J*t ≤ p.a-p.B*t := by
    linarith [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr p.hJ.le),p.ez]
  unfold Q
  rw [max_eq_left hd,max_eq_left hr]
  ring

lemma mid_dec (hd : p.δ < p.J) {t s : ℝ} (hu : p.u ≤ t) (hs : t ≤ s) (hz : s ≤ p.z) :
    p.Q s ≤ p.Q t := by
  rw [p.mid hu (hs.trans hz),p.mid (hu.trans hs) hz]
  exact add_le_add_right (mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr hd.le)) _

lemma tail_inc (h : p.B ≤ p.δ) {t s : ℝ} (ht : p.z ≤ t) (hs : t ≤ s) :
    p.Q t ≤ p.Q s := by
  rw [p.right ht,p.right (ht.trans hs)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)) _

lemma before (hd : p.δ < p.J) {t : ℝ} (ht : 0 ≤ t) (hz : t ≤ p.z) : p.Q t ≤ p.U := by
  rcases le_total p.u t with h|h
  · exact le_trans (p.mid_dec hd le_rfl h hz) (le_max_right _ _)
  rcases le_total 0 (p.δ-p.J+p.B) with hk|hk
  · apply le_trans _ (le_max_right _ _)
    rw [p.left h,p.left le_rfl]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h hk) _
  · apply le_trans _ (le_max_left _ _)
    rw [p.left h,p.left p.hu]
    exact add_le_add_right (mul_le_mul_of_nonpos_left ht hk) _

lemma later_floor (hd : p.δ < p.J) (h : p.B ≤ p.δ) {t s : ℝ} (hs : t < s)
    (hf : p.Q s < p.Q t) : p.Q p.z ≤ p.Q s := by
  rcases le_total p.z s with hz|hz
  · exact p.tail_inc h le_rfl hz
  rcases le_total p.u s with hu|hu
  · exact p.mid_dec hd hu hz le_rfl
  have hk : p.δ-p.J+p.B ≤ 0 := by
    by_contra! hk
    rw [p.left hu,p.left (hs.le.trans hu)] at hf
    linarith [mul_lt_mul_of_pos_left hs hk]
  apply le_trans (p.mid_dec hd le_rfl p.huz.le le_rfl)
  rw [p.left le_rfl,p.left hu]
  exact add_le_add_right (mul_le_mul_of_nonpos_left hu hk) _


lemma necessary {T : Bool} {L t s : ℝ} (hd : p.δ < p.J)
    (ht : 0 ≤ t) (hs : t < s) (hw : p.winsD T L t) (hr : p.winsR T L s) :
    p.threshold T L := by
  have hq : p.Q s ≤ L := hr.elim (fun h => h.le) (fun h => h.2.2.le)
  have hg := hq.trans_lt hw.1
  refine ⟨hd,hw.1.trans_le ?_,?_⟩
  · rcases le_total t p.z with h|h
    · exact p.before hd ht h
    have hδ : p.δ ≤ p.B := by
      by_contra! hδ
      exact not_lt_of_ge (p.tail_inc hδ.le h hs.le) hg
    apply le_trans _ (p.before hd (p.hu.trans p.huz.le) le_rfl)
    rw [p.right h,p.right le_rfl]
    exact add_le_add_right (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr hδ)) _
  rcases lt_or_ge p.δ p.B with h|h
  · exact Or.inl h
  right
  have hz := p.later_floor hd h hs hg
  rcases hr with h'|⟨hT,hs',hq'⟩
  · exact Or.inl (hz.trans_lt h')
  rcases h.eq_or_lt with h'|h'
  · right
    refine ⟨hT,h'.symm,?_⟩
    rw [←hq',p.right le_rfl,p.right hs'.le,h']
    ring
  · left
    rw [←hq',p.right le_rfl,p.right hs'.le]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hs' (sub_pos.mpr h')) _

lemma first {T : Bool} {L : ℝ} (h : L < p.U) :
    ∃ t, 0 ≤ t ∧ t < p.z ∧ p.winsD T L t := by
  rcases lt_max_iff.mp h with h|h
  · exact ⟨0,le_rfl,p.hu.trans_lt p.huz,h,fun _ => p.hu.trans p.huz.le⟩
  · exact ⟨p.u,p.hu,p.huz,h,fun _ => p.huz.le⟩

lemma last {T : Bool} {L : ℝ} (h : p.threshold T L) :
    ∃ s, p.z ≤ s ∧ p.winsR T L s := by
  rcases h.2.2 with hd|hq|⟨ht,hd,hq⟩
  · let s := max p.z ((p.a-L)/(p.B-p.δ)+1)
    have hs : p.z ≤ s := le_max_left _ _
    have hl : (p.a-L)/(p.B-p.δ) < s :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hm := (div_lt_iff₀ (sub_pos.mpr hd)).mp hl
    refine ⟨s,hs,Or.inl ?_⟩
    rw [p.right hs]
    linarith
  · exact ⟨p.z,le_rfl,Or.inl hq⟩
  · refine ⟨p.z+1,(lt_add_one _).le,Or.inr ⟨ht,lt_add_one _,?_⟩⟩
    rw [←hq,p.right (lt_add_one _).le,p.right le_rfl,hd]
    ring

theorem reversal {T : Bool} {L : ℝ} (h : p.threshold T L) :
    ∃ t s, 0 ≤ t ∧ t < s ∧ p.winsD T L t ∧ p.winsR T L s := by
  obtain ⟨t,ht,htz,hf⟩ := p.first (T:=T) h.2.1
  obtain ⟨s,hs,hl⟩ := p.last h
  exact ⟨t,s,ht,htz.trans_le hs,hf,hl⟩

end Lines
end QR02.Oil
