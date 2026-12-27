import QR01Bound
import QR01Endless

/-!
# Q-R01, examples with linear demand

Residual demand for the exporter's oil is `A - p`, extraction is free, the sanctioning country needs one unit
of oil, both utilities are `-1/c` over the relevant range. Every pattern of the classification occurs in
this family.
-/

open Set

namespace QR01

/-- Parameters: choke price `A`, free quantity `cap`, date 0 cost of default `φ0`, difference `Δ = κ - φ0`,
resources `e` of a defaulting debtor without oil revenue, revenue `rh` at which the debtor is indifferent,
debt `B` due at date 1, floor `fl`, share `α` of the debt held in the sanctioning country. -/
structure Lin where
  A : ℝ
  cap : ℝ
  φ0 : ℝ
  Δ : ℝ
  e : ℝ
  rh : ℝ
  B : ℝ
  fl : ℝ
  α : ℝ

namespace Lin

variable (l : Lin)

noncomputable def debtor : Debtor where
  y0 := l.φ0 + l.e
  y1 := l.B + (l.e + l.rh) / 2
  κ := l.φ0 + l.Δ
  B := l.B
  φ0 := l.φ0
  φ1 := l.B + l.Δ / 2
  β := 1 / 2
  fl := l.fl
  U := crra2
  V := later1

noncomputable def world : World where
  B := fun z => (l.A + 1) * min z 1
  E := fun p => l.A - p - 1
  C := fun _ => 0
  cap := l.cap
  D := l.debtor
  G := fun w => w
  α := l.α
  βh := 1 / 2

/-- Admissible parameters. -/
structure Ok : Prop where
  cap0 : 0 < l.cap
  capA : l.cap < l.A
  fl0 : 0 < l.fl
  fle : l.fl ≤ l.e
  rh0 : 0 ≤ l.rh
  feas : l.fl ≤ l.e + l.rh - l.Δ
  d1 : 1 ≤ l.e + l.rh
  d2 : 1 ≤ l.e + l.rh - l.Δ
  Δ0 : l.Δ ≠ 0
  α0 : 0 ≤ l.α
  owed : 0 ≤ l.φ0 + l.Δ + 1 / 2 * l.B

variable {l}

lemma debtor_regular (h : l.Ok) : l.debtor.Regular where
  β_pos := by norm_num [debtor]
  concave := crra2_concave.subset (fun x hx => by
    have := h.fl0; simp only [debtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith) (convex_Ici _)
  mono := crra2_mono.mono fun x hx => by
    have := h.fl0; simp only [debtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith
  cont := crra2_cont.mono fun x hx => by
    have := h.fl0; simp only [debtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith
  mono1 := later1_mono
  floor := by have := h.fle; simp only [debtor]; linarith

/-- Which decision is optimal at oil revenue `v`: repayment needs `v ≥ rh` if it costs more now, and `v ≤ rh` if
it costs less now. At `v = rh` both are optimal. -/
lemma best_iff (h : l.Ok) {v : ℝ} (hv : 0 ≤ v) (r : Bool) :
    l.debtor.Best r (l.debtor.y0 + v) ↔
      if r then 0 ≤ l.Δ * (v - l.rh) else l.Δ * (v - l.rh) ≤ 0 := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := h
  have hy : l.debtor.y0 = l.φ0 + l.e := rfl
  have wf : l.debtor.war false (l.debtor.y0 + v) = l.e + v := by
    simp only [Debtor.war, Debtor.now, debtor, Bool.false_eq_true, ite_false]; ring
  have wt : l.debtor.war true (l.debtor.y0 + v) = l.e + v - l.Δ := by
    simp only [Debtor.war, Debtor.now, debtor, ite_true]; ring
  have ff : l.debtor.Feasible false (l.debtor.y0 + v) := by
    unfold Debtor.Feasible; rw [wf]; show l.fl ≤ _; linarith
  have e1 : later1 ((l.e + l.rh) / 2) = -((l.e + l.rh) / 2)⁻¹ := ite_eq_left (by linarith)
  have e2 : later1 ((l.e + l.rh - l.Δ) / 2) = -((l.e + l.rh - l.Δ) / 2)⁻¹ := ite_eq_left (by linarith)
  have p1 : 0 < l.e + v := by linarith
  have p2 : 0 < l.e + l.rh := by linarith
  have p3 : 0 < l.e + l.rh - l.Δ := by linarith
  have vf : l.debtor.value false (l.debtor.y0 + v) = -(l.e + v)⁻¹ - (l.e + l.rh - l.Δ)⁻¹ := by
    unfold Debtor.value; rw [wf]
    show crra2 (l.e + v) + 1 / 2 * later1 (l.B + (l.e + l.rh) / 2 - (l.B + l.Δ / 2)) = _
    rw [show l.B + (l.e + l.rh) / 2 - (l.B + l.Δ / 2) = (l.e + l.rh - l.Δ) / 2 by ring, e2]
    unfold crra2; field_simp; ring
  have vt : l.debtor.value true (l.debtor.y0 + v) = crra2 (l.e + v - l.Δ) - (l.e + l.rh)⁻¹ := by
    unfold Debtor.value; rw [wt]
    show crra2 (l.e + v - l.Δ) + 1 / 2 * later1 (l.B + (l.e + l.rh) / 2 - l.B) = _
    rw [show l.B + (l.e + l.rh) / 2 - l.B = (l.e + l.rh) / 2 by ring, e1]
    field_simp; ring
  have key : l.fl ≤ l.e + v - l.Δ → ∃ c > 0,
      l.debtor.value true (l.debtor.y0 + v) - l.debtor.value false (l.debtor.y0 + v) = l.Δ * (v - l.rh) * c := by
    intro hf
    have p4 : 0 < l.e + v - l.Δ := by linarith
    refine ⟨(l.e + v + (l.e + l.rh - l.Δ)) / ((l.e + v) * (l.e + v - l.Δ) * (l.e + l.rh) * (l.e + l.rh - l.Δ)),
      by positivity, ?_⟩
    rw [vt, vf]; unfold crra2; field_simp; ring
  have ftiff : l.debtor.Feasible true (l.debtor.y0 + v) ↔ l.fl ≤ l.e + v - l.Δ := by
    unfold Debtor.Feasible; rw [wt]; exact Iff.rfl
  unfold Debtor.Best
  cases r
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨-, H⟩
      by_cases hf : l.fl ≤ l.e + v - l.Δ
      · obtain ⟨c, hc, e⟩ := key hf
        have := H (ftiff.2 hf)
        by_contra hn
        nlinarith [mul_pos (not_le.1 hn) hc]
      · -- repayment is not affordable: revenue is short of `rh` and `Δ > 0`
        have h10 : v < l.rh := by linarith [not_le.1 hf]
        have h11 : 0 < l.Δ := by linarith [not_le.1 hf]
        nlinarith
    · intro H
      refine ⟨ff, fun hf => ?_⟩
      obtain ⟨c, hc, e⟩ := key (ftiff.1 hf)
      nlinarith [mul_nonneg (neg_nonneg.2 H) hc.le]
  · simp only [Bool.not_true, ite_true]
    constructor
    · rintro ⟨hf, H⟩
      obtain ⟨c, hc, e⟩ := key (ftiff.1 hf)
      have := H ff
      by_contra hn
      nlinarith [mul_pos (neg_pos.2 (not_le.1 hn)) hc]
    · intro H
      have hf : l.fl ≤ l.e + v - l.Δ := by
        rcases lt_or_gt_of_ne h9 with h10 | h10
        · linarith
        · have : 0 ≤ v - l.rh := by
            by_contra hn
            nlinarith [mul_pos h10 (neg_pos.2 (not_le.1 hn))]
          linarith
      obtain ⟨c, hc, e⟩ := key hf
      refine ⟨ftiff.2 hf, fun _ => ?_⟩
      nlinarith [mul_nonneg H hc.le]

lemma buys_iff (h : l.Ok) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ l.A) (z : ℝ) : l.world.Buys p z ↔ z = 1 := by
  have := h.cap0; have := h.capA
  unfold World.Buys world
  constructor
  · rintro ⟨h0, H⟩
    have := H 1 zero_le_one
    simp only [min_self] at this
    rcases lt_trichotomy z 1 with hz | hz | hz
    · rw [min_eq_left hz.le] at this; nlinarith
    · exact hz
    · rw [min_eq_right hz.le] at this; nlinarith
  · rintro rfl
    refine ⟨zero_le_one, fun z' hz' => ?_⟩
    simp only [min_self]
    rcases le_total z' 1 with hz | hz
    · rw [min_eq_left hz]; nlinarith
    · rw [min_eq_right hz]; nlinarith

/-- Payoff of the sanctioning country as a function of exports. -/
noncomputable def linPay (l : Lin) (η x : ℝ) (r : Bool) : ℝ :=
  1 + x + (if r then l.α * (l.φ0 + l.Δ + 1 / 2 * l.B) else 0) - η * (l.e + x * (l.A - x) - if r then l.Δ else 0)

lemma play_iff (h : l.Ok) {q p x z : ℝ} {r : Bool} (H : l.world.Play q p x z r) :
    x ∈ Icc 0 l.cap ∧ (if r then 0 ≤ l.Δ * (x * (l.A - x) - l.rh) else l.Δ * (x * (l.A - x) - l.rh) ≤ 0) ∧
      ∀ η, l.world.welfare η p x z r = l.linPay η x r := by
  obtain ⟨hq, hm, hd⟩ := H
  have hp0 := hm.price
  have hz1 : z ≤ 1 := by
    by_contra hc
    have := hm.buys.2 1 zero_le_one
    simp only [world, min_self, min_eq_right (not_le.1 hc).le] at this
    nlinarith [not_le.1 hc]
  have hcl : z + (l.A - p - 1) = x := hm.clear
  have hx0 := hm.quantity.1
  have hxc : x ≤ l.cap := hm.quantity.2.trans (min_le_right _ _)
  have hz := (buys_iff h hp0 (by linarith) z).1 hm.buys
  have hp : p = l.A - x := by rw [hz] at hcl; linarith
  have hv : 0 ≤ x * (l.A - x) := mul_nonneg hx0 (by linarith [h.capA])
  have hrev : p * x - l.world.C x = x * (l.A - x) := by
    show p * x - 0 = _; rw [hp]; ring
  refine ⟨⟨hx0, hxc⟩, ?_, fun η => ?_⟩
  · rw [← best_iff h hv r]
    have hd' : l.debtor.Best r (l.debtor.y0 + (p * x - l.world.C x)) := hd
    rwa [hrev] at hd'
  · unfold World.welfare linPay World.claims
    rw [hrev, hz, hp]
    show (l.A + 1) * min 1 1 - _ + (if r then l.α * (l.φ0 + l.Δ + 1 / 2 * l.B) else 0)
      - η * l.debtor.war r (l.φ0 + l.e + x * (l.A - x)) = _
    rw [min_self]
    cases r <;> simp only [Debtor.war, Debtor.now, debtor, Bool.false_eq_true, ite_false, ite_true] <;> ring

lemma reach (h : l.Ok) {x : ℝ} (hx : x ∈ Icc 0 l.cap) {r : Bool}
    (hr : if r then 0 ≤ l.Δ * (x * (l.A - x) - l.rh) else l.Δ * (x * (l.A - x) - l.rh) ≤ 0) :
    ∃ q p z, l.world.Play q p x z r := by
  have hA := h.capA
  have hp0 : 0 < l.A - x := by linarith [hx.2]
  have hv : 0 ≤ x * (l.A - x) := mul_nonneg hx.1 hp0.le
  refine ⟨x, l.A - x, 1, hx.1, ⟨hp0, ⟨hx.1, le_min le_rfl hx.2⟩, fun x' hx' => ?_,
    (buys_iff h hp0 (by linarith [hx.1]) 1).2 rfl, ?_⟩, ?_⟩
  · show (l.A - x) * x' - 0 ≤ (l.A - x) * x - 0
    have := hx'.2.trans (min_le_left _ _)
    nlinarith
  · show 1 + (l.A - (l.A - x) - 1) = x; ring
  · show l.debtor.Best r (l.debtor.y0 + ((l.A - x) * x - 0))
    rw [sub_zero, mul_comm, best_iff h hv r]; exact hr

lemma world_regular (h : l.Ok) : l.world.Regular (l.A - l.cap) l.cap 1 := by
  have hA := h.capA
  have h0 := h.cap0
  refine ⟨debtor_regular h, convexOn_const 0 (convex_Icc _ _), continuousOn_const, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h.α0, h.owed⟩
  · intro p _ p' _ hpp
    show l.A - p' - 1 < l.A - p - 1; linarith
  · refine ⟨by linarith, ⟨h0.le, (le_min le_rfl le_rfl)⟩, fun x' hx' => ?_, (buys_iff h (by linarith) (by linarith) 1).2 rfl, ?_⟩
    · show (l.A - l.cap) * x' - 0 ≤ (l.A - l.cap) * l.cap - 0
      have := hx'.2.trans (min_le_left _ _)
      change x' ≤ l.cap at this
      nlinarith
    · show 1 + (l.A - (l.A - l.cap) - 1) = l.cap; ring
  · intro z hz; exact (buys_iff h (by linarith) (by linarith) z).1 hz
  · intro p hp
    by_cases hpA : p ≤ l.A
    · exact ⟨1, (buys_iff h hp hpA 1).2 rfl⟩
    · by_cases h1 : p ≤ l.A + 1
      · refine ⟨1, zero_le_one, fun z' hz' => ?_⟩
        show (l.A + 1) * min z' 1 - p * z' ≤ (l.A + 1) * min 1 1 - p * 1
        rw [min_self]
        rcases le_total z' 1 with hz | hz
        · rw [min_eq_left hz]; nlinarith
        · rw [min_eq_right hz]; nlinarith
      · refine ⟨0, le_rfl, fun z' hz' => ?_⟩
        show (l.A + 1) * min z' 1 - p * z' ≤ (l.A + 1) * min 0 1 - p * 0
        rw [min_eq_left zero_le_one]
        have := min_le_left z' 1
        nlinarith [not_le.1 h1]
  · intro x hx
    have hpp : 0 < l.A - x := by linarith [hx.2]
    refine ⟨l.A - x, 1, hpp, (buys_iff h hpp (by linarith [hx.1]) 1).2 rfl, ?_⟩
    show 1 + (l.A - (l.A - x) - 1) = x; ring
  · exact monotone_id

/-- To identify the outcome it is enough to compare one play with all quantities. -/
lemma only_of (h : l.Ok) {η xs : ℝ} {r : Bool} (hx : xs ∈ Icc 0 l.cap)
    (hr : if r then 0 ≤ l.Δ * (xs * (l.A - xs) - l.rh) else l.Δ * (xs * (l.A - xs) - l.rh) ≤ 0)
    (h1 : ∀ x ∈ Icc 0 l.cap, (if r then 0 ≤ l.Δ * (x * (l.A - x) - l.rh) else l.Δ * (x * (l.A - x) - l.rh) ≤ 0) →
      l.linPay η x r ≤ l.linPay η xs r)
    (h2 : ∀ x ∈ Icc 0 l.cap, (if !r then 0 ≤ l.Δ * (x * (l.A - x) - l.rh) else l.Δ * (x * (l.A - x) - l.rh) ≤ 0) →
      l.linPay η x (!r) < l.linPay η xs r) : l.world.Only η r := by
  obtain ⟨q, p, z, hp⟩ := reach h hx hr
  have ew := (play_iff h hp).2.2 η
  refine ⟨⟨q, p, xs, z, hp, fun q' p' x' z' r' hp' => ?_⟩, ?_⟩
  · obtain ⟨a, b, c⟩ := play_iff h hp'
    rw [c, ew]
    by_cases e : r' = r
    · subst e; exact h1 _ a b
    · have e' : r' = !r := by cases r <;> cases r' <;> simp_all
      subst e'; exact (h2 _ a b).le
  · rintro ⟨q', p', x', z', hp', hb⟩
    obtain ⟨a, b, c⟩ := play_iff h hp'
    have := hb _ _ _ _ _ hp
    rw [ew, c] at this
    exact absurd (h2 _ a b) (not_lt.2 this)

end Lin

end QR01
