import QR01Falling

/-!
# Q-R01, the mirror case in a market with convex demand

Total demand for the exporter's oil is `(4 - p) ^ 2`, so the price at exports `x` is `4 - √x`; the capacity is 1 and extraction is free. The surplus per unit
of revenue falls. All four longest patterns of `Game.falling` are realised.
-/

open Set

namespace QR01

/-- Parameters of the debtor: date 0 cost of default `φ0`, its excess `Δ` over the payment due, threshold revenue `rh`, share `α` of the debt. -/
structure Bent where
  φ0 : ℝ
  Δ : ℝ
  rh : ℝ
  α : ℝ

namespace Bent

variable (l : Bent)

/-- The debtor of `Lin` with these parameters. -/
noncomputable def lin : Lin := ⟨4, 1, l.φ0, -l.Δ, 1, l.rh, 3 / 2, 1 / 2, l.α⟩

noncomputable def world : World where
  B := fun z => (4 + 1) * min z 1
  E := fun p => (4 - p) * |4 - p| - 1
  C := fun _ => 0
  cap := 1
  D := l.lin.debtor
  G := fun w => w
  α := l.α
  βh := 1 / 2

structure Ok : Prop where
  Δ0 : 0 < l.Δ
  rh0 : 0 ≤ l.rh
  α0 : 0 < l.α
  owed : 0 < l.φ0 - l.Δ + 3 / 4

variable {l}

lemma lin_ok (h : l.Ok) : l.lin.Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> simp only [lin] <;> linarith

lemma buys (h : l.Ok) {p : ℝ} (h0 : 0 < p) (hp : p ≤ 4) (z : ℝ) : l.world.Buys p z ↔ z = 1 :=
  Lin.buys_iff (lin_ok h) h0 (show p ≤ l.lin.A from hp) z

lemma sq_strict {u v : ℝ} (h : u < v) : u * |u| < v * |v| := by
  rcases le_total 0 u with a | a <;> rcases le_total 0 v with b | b
  · rw [abs_of_nonneg a, abs_of_nonneg b]; nlinarith
  · linarith
  · rw [abs_of_nonpos a, abs_of_nonneg b]; nlinarith [mul_nonneg b b, mul_nonneg (neg_nonneg.2 a) (neg_nonneg.2 a), sq_nonneg (u + v)]
  · rw [abs_of_nonpos a, abs_of_nonpos b]; nlinarith

lemma regular (h : l.Ok) : l.world.Regular 3 1 1 := by
  have ok := lin_ok h
  refine ⟨Lin.debtor_regular ok, convexOn_const 0 (convex_Icc _ _), continuousOn_const, rfl, ?_, ?_, ?_, ?_, ?_, monotone_id, h.α0.le, ?_⟩
  · intro p _ p' _ hpp
    show (4 - p') * |4 - p'| - 1 < (4 - p) * |4 - p| - 1
    have := sq_strict (show 4 - p' < 4 - p by linarith)
    linarith
  · refine ⟨by norm_num, ⟨zero_le_one, (le_min le_rfl le_rfl)⟩, fun x' hx' => ?_, (buys h (by norm_num) (by norm_num) 1).2 rfl, ?_⟩
    · have := hx'.2.trans (min_le_left _ _)
      change x' ≤ 1 at this
      show (3:ℝ) * x' - 0 ≤ 3 * 1 - 0
      linarith
    · show (1:ℝ) + ((4 - 3) * |4 - 3| - 1) = 1; norm_num
  · intro z hz; exact (buys h (by norm_num) (by norm_num) z).1 hz
  · intro p hp
    have := (Lin.world_regular ok).purchase p hp
    exact this
  · intro x hx
    have h1 : √x ≤ 1 := Real.sqrt_le_one.2 hx.2
    have h2 := Real.sqrt_nonneg x
    refine ⟨4 - √x, 1, by linarith, (buys h (by linarith) (by linarith) 1).2 rfl, ?_⟩
    show (1:ℝ) + ((4 - (4 - √x)) * |4 - (4 - √x)| - 1) = x
    rw [show 4 - (4 - √x) = √x by ring, abs_of_nonneg h2, Real.mul_self_sqrt hx.1]; ring
  · show 0 ≤ l.φ0 + -l.Δ + 1 / 2 * (3 / 2)
    linarith [h.owed]

lemma price (h : l.Ok) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : l.world.price (t ^ 2) = 4 - t := by
  obtain ⟨h0, h1⟩ := ht
  refine (World.price_unique (regular h) (x := t ^ 2) (p := 4 - t) (z := 1) ⟨sq_nonneg t, by nlinarith⟩ (by linarith)
    ((buys h (by linarith) (by linarith) 1).2 rfl) ?_).symm
  show (1:ℝ) + ((4 - (4 - t)) * |4 - (4 - t)| - 1) = t ^ 2
  rw [show 4 - (4 - t) = t by ring, abs_of_nonneg h0]; ring

lemma revenue (h : l.Ok) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (World.game l.world 1).ρ (t ^ 2) = t ^ 2 * (4 - t) := by
  show l.world.price (t ^ 2) * t ^ 2 - 0 = _
  rw [price h ht]; ring

lemma surplus (h : l.Ok) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (World.game l.world 1).S (t ^ 2) = 1 + t := by
  have reg := regular h
  have hx : t ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  obtain ⟨a, b, -⟩ := World.price_spec reg hx
  rw [price h ht] at a b
  have e := (buys h a (by linarith [ht.1]) _).1 b
  show (4 + 1) * min (l.world.bought (t ^ 2)) 1 - l.world.price (t ^ 2) * l.world.bought (t ^ 2) = _
  rw [e, price h ht, min_self]; ring

lemma root {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ∃ t ∈ Icc (0:ℝ) 1, x = t ^ 2 :=
  ⟨√x, ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.2 hx.2⟩, (Real.sq_sqrt hx.1).symm⟩

/-- The premise holds in this market. -/
lemma is_falling (h : l.Ok) : (World.game l.world 1).Falling where
  ρ_mono := by
    intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := root hx
    obtain ⟨t, ht, rfl⟩ := root hy
    rw [revenue h hs, revenue h ht]
    have hst : s < t := by by_contra hc; nlinarith [hs.1, ht.1, not_lt.1 hc]
    obtain ⟨a1, a2⟩ := hs; obtain ⟨b1, b2⟩ := ht
    have : 0 < (t - s) * (4 * (s + t) - (s ^ 2 + s * t + t ^ 2)) := by
      refine mul_pos (by linarith) ?_
      nlinarith [mul_nonneg a1 b1]
    nlinarith
  slope := by
    intro a' ha' b' hb' c' hc' d' hd' hab hcd hac hbd
    obtain ⟨a, ha, rfl⟩ := root ha'
    obtain ⟨b, hb, rfl⟩ := root hb'
    obtain ⟨c, hc, rfl⟩ := root hc'
    obtain ⟨d, hd, rfl⟩ := root hd'
    clear ha' hb' hc' hd'
    rw [revenue h ha, revenue h hb, revenue h hc, revenue h hd, surplus h ha, surplus h hb, surplus h hc, surplus h hd]
    have o1 : a < b := by by_contra hn; nlinarith [ha.1, hb.1, not_lt.1 hn]
    have o2 : c < d := by by_contra hn; nlinarith [hc.1, hd.1, not_lt.1 hn]
    have o3 : a ≤ c := by by_contra hn; nlinarith [ha.1, hc.1, not_le.1 hn]
    have o4 : b ≤ d := by by_contra hn; nlinarith [hb.1, hd.1, not_le.1 hn]
    obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; obtain ⟨c1, c2⟩ := hc; obtain ⟨d1, d2⟩ := hd
    have k : 4 * (a + b) - (a ^ 2 + a * b + b ^ 2) ≤ 4 * (c + d) - (c ^ 2 + c * d + d ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 o3) (show 0 ≤ 4 - a - c - b by linarith), mul_nonneg (sub_nonneg.2 o4) (show 0 ≤ 4 - b - d - c by linarith)]
    have := mul_le_mul_of_nonneg_left k (mul_nonneg (sub_pos.2 o2).le (sub_pos.2 o1).le)
    linear_combination this

/-- Payoff in terms of the root `t` of the exported quantity. -/
noncomputable def val (l : Bent) (η t : ℝ) (r : Bool) : ℝ :=
  1 + t + (if r then l.α * (l.φ0 - l.Δ + 3 / 4) else 0) - η * (1 + t ^ 2 * (4 - t) + if r then l.Δ else 0)

lemma pay_eq (h : l.Ok) {η t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (r : Bool) : (World.game l.world 1).pay η (t ^ 2) r = l.val η t r := by
  unfold Game.pay Game.claim Game.harm Game.res Debtor.war val
  rw [surplus h ht, revenue h ht]
  cases r
  · show 1 + t + 0 - η * (l.φ0 + 1 + t ^ 2 * (4 - t) - l.φ0) = _
    simp only [Bool.false_eq_true, ite_false]; ring
  · show 1 + t + l.α * (l.φ0 + -l.Δ + 1 / 2 * (3 / 2)) - η * (l.φ0 + 1 + t ^ 2 * (4 - t) - (l.φ0 + -l.Δ)) = _
    simp only [ite_true]; ring

lemma adm_iff (h : l.Ok) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (r : Bool) :
    (World.game l.world 1).Adm (t ^ 2) r ↔ if r then t ^ 2 * (4 - t) ≤ l.rh else l.rh ≤ t ^ 2 * (4 - t) := by
  have hx : t ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  have hv : 0 ≤ t ^ 2 * (4 - t) := mul_nonneg (sq_nonneg t) (by linarith [ht.2])
  have hb := Lin.best_iff (lin_ok h) hv r
  have e : (World.game l.world 1).res (t ^ 2) = l.lin.debtor.y0 + t ^ 2 * (4 - t) := by
    show l.lin.debtor.y0 + (World.game l.world 1).ρ (t ^ 2) = _
    rw [revenue h ht]
  unfold Game.Adm
  rw [e, and_iff_right (show t ^ 2 ∈ Icc 0 (World.game l.world 1).x0 from hx)]
  refine hb.trans ?_
  have hΔ := h.Δ0
  show (if r then 0 ≤ -l.Δ * (t ^ 2 * (4 - t) - l.rh) else -l.Δ * (t ^ 2 * (4 - t) - l.rh) ≤ 0) ↔ _
  cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> intro H
  · by_contra hn; nlinarith [mul_pos hΔ (sub_pos.2 (not_le.1 hn))]
  · nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 H)]
  · by_contra hn; nlinarith [mul_pos hΔ (sub_pos.2 (not_le.1 hn))]
  · nlinarith [mul_nonneg hΔ.le (sub_nonneg.2 H)]

/-- One play that beats every play with the other outcome identifies the outcome; the best play exists by continuity. -/
lemma only_of (h : l.Ok) {η s : ℝ} (hη : 0 ≤ η) (hs : s ∈ Icc (0:ℝ) 1) {r : Bool}
    (hr : if r then s ^ 2 * (4 - s) ≤ l.rh else l.rh ≤ s ^ 2 * (4 - s))
    (H : ∀ t ∈ Icc (0:ℝ) 1, (if !r then t ^ 2 * (4 - t) ≤ l.rh else l.rh ≤ t ^ 2 * (4 - t)) → l.val η t (!r) < l.val η s r) :
    l.world.Only η r := by
  have reg := regular h
  have hs' := (adm_iff h hs r).2 hr
  have no : ¬ (World.game l.world 1).Out η (!r) := by
    rintro ⟨x, hx, hb⟩
    obtain ⟨t, ht, rfl⟩ := root (show x ∈ Icc (0:ℝ) 1 from hx.1)
    have k := hb _ _ hs'
    rw [pay_eq h hs, pay_eq h ht] at k
    exact absurd (H t ht ((adm_iff h ht (!r)).1 hx)) (not_lt.2 k)
  rw [World.only_iff reg]
  refine ⟨?_, no⟩
  have ex := Game.exists_opt (World.game_regular reg) (World.surplus_cont reg) (show Continuous (World.game l.world 1).G from continuous_id) hη
  cases r
  · exact ex.resolve_left no
  · exact ex.resolve_right no

/-! The four economies. -/

/-- Threshold revenue `7/8`, cost difference `3/4`. -/
noncomputable def b1 : Bent := ⟨1, 3 / 4, 7 / 8, 1 / 4⟩
/-- Threshold revenue `7/8`, cost difference 1. -/
noncomputable def b2 : Bent := ⟨5 / 4, 1, 7 / 8, 2 / 5⟩
/-- Threshold revenue `117/64`, cost difference `3/2`. -/
noncomputable def b3 : Bent := ⟨7 / 4, 3 / 2, 117 / 64, 3 / 10⟩
/-- Threshold revenue `117/64`, cost difference 2. -/
noncomputable def b4 : Bent := ⟨9 / 4, 2, 117 / 64, 3 / 10⟩

lemma b1_ok : b1.Ok := by constructor <;> norm_num [b1]
lemma b2_ok : b2.Ok := by constructor <;> norm_num [b2]
lemma b3_ok : b3.Ok := by constructor <;> norm_num [b3]
lemma b4_ok : b4.Ok := by constructor <;> norm_num [b4]

lemma root_half {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (t ^ 2 * (4 - t) ≤ 7 / 8 → t ≤ 1 / 2) ∧ (7 / 8 ≤ t ^ 2 * (4 - t) → 1 / 2 ≤ t) := by
  obtain ⟨h0, h1⟩ := ht
  have e : t ^ 2 * (4 - t) - 7 / 8 = (t - 1 / 2) * (7 / 4 + 7 / 2 * t - t ^ 2) := by ring
  have p : 0 < 7 / 4 + 7 / 2 * t - t ^ 2 := by nlinarith
  constructor <;> intro H <;> by_contra hn
  · nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) p]
  · nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) p]

lemma root_three {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (t ^ 2 * (4 - t) ≤ 117 / 64 → t ≤ 3 / 4) ∧ (117 / 64 ≤ t ^ 2 * (4 - t) → 3 / 4 ≤ t) := by
  obtain ⟨h0, h1⟩ := ht
  have e : t ^ 2 * (4 - t) - 117 / 64 = (t - 3 / 4) * (39 / 16 + 13 / 4 * t - t ^ 2) := by ring
  have p : 0 < 39 / 16 + 13 / 4 * t - t ^ 2 := by nlinarith
  constructor <;> intro H <;> by_contra hn
  · nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) p]
  · nlinarith [mul_pos (sub_pos.2 (not_le.1 hn)) p]

/-- **Default, repayment, default, repayment**, at the weights 0, 1/4, 3/4 and 8. -/
theorem pattern_DRDR : b1.world.Only 0 false ∧ b1.world.Only (1 / 4) true ∧ b1.world.Only (3 / 4) false ∧ b1.world.Only 8 true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine only_of b1_ok le_rfl (s := 1) ⟨zero_le_one, le_rfl⟩ (by norm_num [b1]) fun t ht hr => ?_
    have c := (root_half ht).1 (by simpa [b1] using hr)
    norm_num [val, b1]; linarith
  · refine only_of b1_ok (by norm_num) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num [b1]) fun t ht hr => ?_
    have c := (root_half ht).2 (by simpa [b1] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b1]
    nlinarith [mul_nonneg h0 (sq_nonneg (t - 2 / 3)), sq_nonneg (t - 2 / 3)]
  · refine only_of b1_ok (by norm_num) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num [b1]) fun t ht hr => ?_
    have c := (root_half ht).1 (by simpa [b1] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b1]
    nlinarith [mul_nonneg h0 (sq_nonneg (t - 1 / 5)), sq_nonneg (t - 1 / 5)]
  · refine only_of b1_ok (by norm_num) (s := 0) ⟨le_rfl, zero_le_one⟩ (by norm_num [b1]) fun t ht hr => ?_
    have c := (root_half ht).2 (by simpa [b1] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b1]
    nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 h1), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 h1))]

/-- **Default, repayment, default**, at the weights 0, 1/4 and 2. -/
theorem pattern_DRD : b2.world.Only 0 false ∧ b2.world.Only (1 / 4) true ∧ b2.world.Only 2 false := by
  refine ⟨?_, ?_, ?_⟩
  · refine only_of b2_ok le_rfl (s := 1) ⟨zero_le_one, le_rfl⟩ (by norm_num [b2]) fun t ht hr => ?_
    have c := (root_half ht).1 (by simpa [b2] using hr)
    norm_num [val, b2]; linarith
  · refine only_of b2_ok (by norm_num) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num [b2]) fun t ht hr => ?_
    have c := (root_half ht).2 (by simpa [b2] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b2]
    nlinarith [mul_nonneg h0 (sq_nonneg (t - 2 / 3)), sq_nonneg (t - 2 / 3)]
  · refine only_of b2_ok (by norm_num) (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num [b2]) fun t ht hr => ?_
    have c := (root_half ht).1 (by simpa [b2] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b2]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 c), mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 c)), sq_nonneg (t - 1 / 16)]

/-- **Repayment, default, repayment**, at the weights 0, 1/2 and 4. -/
theorem pattern_RDR : b3.world.Only 0 true ∧ b3.world.Only (1 / 2) false ∧ b3.world.Only 4 true := by
  refine ⟨?_, ?_, ?_⟩
  · refine only_of b3_ok le_rfl (s := 3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num [b3]) fun t ht hr => ?_
    norm_num [val, b3]; linarith [ht.2]
  · refine only_of b3_ok (by norm_num) (s := 3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num [b3]) fun t ht hr => ?_
    have c := (root_three ht).1 (by simpa [b3] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b3]
    nlinarith [mul_nonneg h0 (sq_nonneg (t - 3 / 10)), sq_nonneg (t - 3 / 10)]
  · refine only_of b3_ok (by norm_num) (s := 0) ⟨le_rfl, zero_le_one⟩ (by norm_num [b3]) fun t ht hr => ?_
    have c := (root_three ht).2 (by simpa [b3] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b3]
    nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 h1), mul_nonneg h0 (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 h1))]

/-- **Repayment, default**, at the weights 0 and 1. -/
theorem pattern_RD : b4.world.Only 0 true ∧ b4.world.Only 1 false := by
  refine ⟨?_, ?_⟩
  · refine only_of b4_ok le_rfl (s := 3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num [b4]) fun t ht hr => ?_
    norm_num [val, b4]; linarith [ht.2]
  · refine only_of b4_ok (by norm_num) (s := 3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num [b4]) fun t ht hr => ?_
    have c := (root_three ht).1 (by simpa [b4] using hr)
    obtain ⟨h0, h1⟩ := ht
    norm_num [val, b4]
    nlinarith [mul_nonneg h0 (sq_nonneg (t - 1 / 8)), sq_nonneg (t - 1 / 8)]

lemma high_iff (h : l.Ok) (hΔ : l.Δ ≤ 3) : World.High l.world 3 1 ↔ l.Δ + l.rh ≤ 3 := by
  have hb := Lin.best_iff (lin_ok h) (v := 3 - l.Δ) (by linarith) false
  have e : l.world.D.y0 + (3 * 1 - l.world.C 1) - (l.world.D.φ0 - l.world.D.κ) = l.lin.debtor.y0 + (3 - l.Δ) := by
    show l.lin.debtor.y0 + (3 * 1 - 0) - (l.φ0 - (l.φ0 + -l.Δ)) = _
    ring
  unfold World.High
  rw [e]
  refine hb.trans ?_
  show (if false then _ else -l.Δ * (3 - l.Δ - l.rh) ≤ 0) ↔ _
  simp only [Bool.false_eq_true, ite_false]
  have := h.Δ0
  constructor <;> intro H <;> nlinarith

lemma low_iff (h : l.Ok) : World.Low l.world ↔ l.Δ ≤ l.rh := by
  have hb := Lin.best_iff (lin_ok h) (v := l.Δ) h.Δ0.le true
  have e : l.world.D.y0 + (l.world.D.φ0 - l.world.D.κ) = l.lin.debtor.y0 + l.Δ := by
    show l.lin.debtor.y0 + (l.φ0 - (l.φ0 + -l.Δ)) = _
    ring
  unfold World.Low
  rw [e]
  refine hb.trans ?_
  show (if true then 0 ≤ -l.Δ * (l.Δ - l.rh) else _) ↔ _
  simp only [ite_true]
  have := h.Δ0
  constructor <;> intro H <;> nlinarith

lemma not_free (h : l.Ok) (hr : l.rh < 3) : ¬ l.world.Free 3 1 true := by
  have hb := Lin.best_iff (lin_ok h) (v := 3) (by norm_num) true
  intro hf
  have : l.lin.debtor.Best true (l.lin.debtor.y0 + 3) := by
    have e : l.world.D.y0 + (3 * 1 - l.world.C 1) = l.lin.debtor.y0 + 3 := by
      show l.lin.debtor.y0 + (3 * 1 - 0) = _; ring
    unfold World.Free at hf
    rw [e] at hf; exact hf
  have := hb.1 this
  change (if true then 0 ≤ -l.Δ * (3 - l.rh) else _) at this
  simp only [ite_true] at this
  nlinarith [h.Δ0]

end Bent

namespace World

/-- Default costs more now, the debtor defaults without sanctions, net revenue rises and the surplus per unit of revenue falls with the quantity. -/
structure Mirror (W : World) (pf xf zf : ℝ) : Prop where
  regular : W.Regular pf xf zf
  strict : W.Strict
  sooner : W.D.κ < W.D.φ0
  free : ¬ W.Free pf xf true
  falling : (game W xf).Falling

end World

lemma Bent.mirror {l : Bent} (h : l.Ok) (hr : l.rh < 3) : World.Mirror l.world 3 1 1 := by
  refine ⟨Bent.regular h, ⟨strictMono_id, continuous_id, ?_⟩, ?_, Bent.not_free h hr, Bent.is_falling h⟩
  · show 0 < l.α * (l.φ0 + -l.Δ + 1 / 2 * (3 / 2))
    exact mul_pos h.α0 (by linarith [h.owed])
  · show l.φ0 + -l.Δ < l.φ0; linarith [h.Δ0]

/-- **The mirror classification, sharp.** When the surplus per unit of the exporter's revenue falls, `High` and `Low` decide which patterns are possible, for
every increasing damage function; the longest is default, repayment, default, repayment. Each of the four longest patterns occurs, all in one oil market. -/
theorem mirror_market :
    (∀ W pf xf zf, World.Mirror W pf xf zf →
      (¬ Changes W.Only 4 false ∧ ¬ Changes W.Only 3 true) ∧
      (¬ W.High pf xf → ¬ Changes W.Only 2 false) ∧ (¬ W.Low → ¬ Changes W.Only 2 true) ∧ (¬ W.High pf xf → ¬ W.Low → ¬ Changes W.Only 1 false)) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ W.High pf xf ∧ W.Low ∧ Changes W.Only 3 false) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ W.High pf xf ∧ ¬ W.Low ∧ Changes W.Only 2 false) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ ¬ W.High pf xf ∧ W.Low ∧ Changes W.Only 2 true) ∧
    (∃ W pf xf zf, World.Mirror W pf xf zf ∧ ¬ W.High pf xf ∧ ¬ W.Low ∧ Changes W.Only 1 true) := by
  refine ⟨fun W pf xf zf m => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h, -, hκ, -, hf⟩ := m
    have reg := World.game_regular h
    simp only [World.changes_iff h]
    have e1 : (World.game W xf).res (World.game W xf).x0 = W.D.y0 + (pf * xf - W.C xf) := by
      show W.D.y0 + (W.price xf * xf - W.C xf) = _
      rw [World.price_free h]
    have e2 : (World.game W xf).res 0 = W.D.y0 := by
      show W.D.y0 + (W.price 0 * 0 - W.C 0) = _
      rw [h.cost_zero]; ring
    obtain ⟨f0, f1, f2, f3⟩ := Game.falling reg hf hκ
    rw [e1] at f1 f3
    rw [e2] at f2 f3
    have fl := h.debtor.floor
    have hv : 0 ≤ pf * xf - W.C xf := by
      have := reg.ρ_nonneg _ (Game.mem_x0 reg)
      change 0 ≤ W.price xf * xf - W.C xf at this
      rwa [World.price_free h] at this
    have hH : ¬ W.High pf xf → W.D.Best true (W.D.y0 + (pf * xf - W.C xf) - (W.D.φ0 - W.D.κ)) := fun a =>
      (Debtor.best_or _ (Or.inl (by unfold Debtor.Feasible Debtor.war Debtor.now; simp only [ite_true]; linarith))).resolve_right a
    have hL : ¬ W.Low → W.D.Best false (W.D.y0 + (W.D.φ0 - W.D.κ)) := fun a =>
      (Debtor.best_or _ (Or.inr (by unfold Debtor.Feasible Debtor.war Debtor.now; simp only [Bool.false_eq_true, ite_false]; linarith))).resolve_left a
    exact ⟨⟨fun c => f0 (by simpa using c.tail), f0⟩, fun a => f1 (hH a), fun a => f2 (hL a), fun a b => f3 (hH a) (hL b)⟩
  · obtain ⟨a, b, c, d⟩ := Bent.pattern_DRDR
    refine ⟨_, _, _, _, Bent.mirror Bent.b1_ok (by norm_num [Bent.b1]), ?_, ?_,
      changes_three le_rfl (by norm_num : (0:ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 8) a b c d⟩
    · rw [Bent.high_iff Bent.b1_ok (by norm_num [Bent.b1])]; norm_num [Bent.b1]
    · rw [Bent.low_iff Bent.b1_ok]; norm_num [Bent.b1]
  · obtain ⟨a, b, c⟩ := Bent.pattern_DRD
    refine ⟨_, _, _, _, Bent.mirror Bent.b2_ok (by norm_num [Bent.b2]), ?_, ?_,
      changes_two le_rfl (by norm_num : (0:ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 2) a b c⟩
    · rw [Bent.high_iff Bent.b2_ok (by norm_num [Bent.b2])]; norm_num [Bent.b2]
    · rw [Bent.low_iff Bent.b2_ok]; norm_num [Bent.b2]
  · obtain ⟨a, b, c⟩ := Bent.pattern_RDR
    refine ⟨_, _, _, _, Bent.mirror Bent.b3_ok (by norm_num [Bent.b3]), ?_, ?_,
      changes_two le_rfl (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 4) a b c⟩
    · rw [Bent.high_iff Bent.b3_ok (by norm_num [Bent.b3])]; norm_num [Bent.b3]
    · rw [Bent.low_iff Bent.b3_ok]; norm_num [Bent.b3]
  · obtain ⟨a, b⟩ := Bent.pattern_RD
    refine ⟨_, _, _, _, Bent.mirror Bent.b4_ok (by norm_num [Bent.b4]), ?_, ?_,
      changes_one le_rfl (by norm_num : (0:ℝ) < 1) a b⟩
    · rw [Bent.high_iff Bent.b4_ok (by norm_num [Bent.b4])]; norm_num [Bent.b4]
    · rw [Bent.low_iff Bent.b4_ok]; norm_num [Bent.b4]

end QR01
