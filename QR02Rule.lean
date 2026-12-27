import QR02AllOwnershipFixed
import QR02FixedSimple
open QR01
namespace QR02.Oil.SCut
variable {w : Oil} {s : Shares} {D : Debtor} {b L : ℝ} (c : w.SCut s D b)
include c

theorem gain_simple_iff (hL : 0 ≤ L) :
    Changes (w.shareOnly s D id L true) 1 false ∧ ¬ Changes (w.shareOnly s D id L false) 1 false ↔
      D.φ0-D.κ = w.cash s b ∧ L = w.surplus b := by
  rw [c.fixed_priority_gain hL]
  change _ ↔ c.lines.δ = c.lines.B ∧ L = c.lines.a
  constructor
  · rintro ⟨h,k,_⟩
    exact ⟨h,k.symm.trans (c.lines.exceptional_gap h).1⟩
  · rintro ⟨h,k⟩
    obtain ⟨hf,hu⟩ := c.lines.exceptional_gap h
    exact ⟨h,hf.trans k.symm,k.trans_lt hu⟩

/-- Among markets with total existence, the entire label correspondence
differs between the rules exactly at the exceptional pair of equalities. -/
theorem total_disagreement (hL : 0 ≤ L)
    (ha : ∀ t, 0 ≤ t → ∀ u, ∃ r, w.shareOut s D id L u t r) :
    (∃ t ≥ 0, ∃ r, ¬ (w.shareOut s D id L false t r ↔ w.shareOut s D id L true t r)) ↔
      D.φ0-D.κ = w.cash s b ∧ L = w.surplus b := by
  let p := c.lines
  obtain ⟨hd,hh⟩ := (c.fixed_total hL).mp ha
  change p.δ ≤ p.B at hd
  change p.Q p.z ≤ L at hh
  change _ ↔ p.δ = p.B ∧ L = p.a
  constructor
  · rintro ⟨t,ht,r,h⟩
    cases r
    · rw [c.out_D hL ht false,c.out_D hL ht true] at h
      have hq : L ≤ p.Q t := by
        by_contra hn
        exact h ⟨fun k => (hn k.1).elim, fun k => (hn k.1).elim⟩
      have hz : p.z < t := lt_of_not_ge fun he => h
        ⟨fun k => ⟨k.1,fun _ => he⟩,fun k => ⟨k.1,fun _ => he⟩⟩
      rw [p.right hz.le] at hq
      rw [p.right le_rfl] at hh
      have hδ : p.δ = p.B := hd.eq_or_lt.resolve_right (fun k => by
        nlinarith [mul_pos (sub_pos.mpr k) (sub_pos.mpr hz)])
      exact ⟨hδ,by rw [hδ] at hq hh; linarith⟩
    · rw [c.out_R hL ht false,c.out_R hL ht true] at h
      exact (h Iff.rfl).elim
  · rintro ⟨hδ,rfl⟩
    have ht : 0 ≤ p.z+1 := by linarith [p.hu,p.huz]
    refine ⟨p.z+1,ht,false,?_⟩
    rw [c.out_D (show 0 ≤ p.a from hL) ht false,c.out_D hL ht true]
    intro h
    have hq : p.a ≤ p.Q (p.z+1) := by
      rw [p.right (by linarith),hδ]
      linarith
    have he : p.z+1 ≤ p.z := (h.mp ⟨hq,fun he => (Bool.false_ne_true he).elim⟩).2 rfl
    linarith
end QR02.Oil.SCut
