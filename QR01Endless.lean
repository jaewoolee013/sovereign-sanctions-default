import QR01World
import QR01Wave

/-!
# Q-R01, one economy with infinitely many changes of the outcome

Default costs more at date 0 than the payment that is due (`φ0 > κ`), and the debt due later exceeds the
later cost of default (`B > φ1`): the configuration at the point of indifference in the financial
sanctions model of the literature. The sanctioning country needs one unit of oil. The primitives do
not depend on the weight `η`. For every integer `η = k` beyond a bound the best sanction leads to default when `k`
is even and to repayment when `k` is odd.
-/

open Set Real

namespace QR01

/-- Net revenue as a function of the gap between the choke price and the price. -/
noncomputable def rev (s : ℝ) : ℝ := if s ≤ 1 then wave s else 19 / 75 + (s - 1) ^ 2 / 4

lemma rev_zero : rev 0 = 0 := by simp [rev, wave_zero]

lemma rev_low {s : ℝ} (h : s ≤ 1) : rev s = wave s := ite_eq_left h

lemma rev_high {s : ℝ} (h : 1 ≤ s) : rev s = 19 / 75 + (s - 1) ^ 2 / 4 := by
  rcases h.eq_or_lt with rfl | h
  · rw [rev_low le_rfl, wave_one]; norm_num
  · exact ite_eq_right (not_le.2 h)

lemma rev_strictMono : StrictMonoOn rev (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rcases le_total b 1 with h | h
  · rw [rev_low h, rev_low (hab.le.trans h)]
    exact wave_strictMono ⟨ha, hab.le.trans h⟩ ⟨hb, h⟩ hab
  · rcases le_total a 1 with h' | h'
    · rw [rev_low h', rev_high h]
      have h1 : wave a ≤ wave 1 := wave_strictMono.monotoneOn ⟨ha, h'⟩ ⟨zero_le_one, le_rfl⟩ h'
      rw [wave_one] at h1
      rcases h'.eq_or_lt with e | e
      · rw [e] at hab
        have : 0 < (b - 1) ^ 2 := by have := sub_pos.2 hab; positivity
        linarith
      · have : wave a < wave 1 := wave_strictMono ⟨ha, h'⟩ ⟨zero_le_one, le_rfl⟩ e
        rw [wave_one] at this
        nlinarith [sq_nonneg (b - 1)]
    · rw [rev_high h', rev_high h]
      nlinarith

lemma rev_continuous : Continuous rev := by
  unfold rev
  refine wave_continuous.if_le (by fun_prop) continuous_id continuous_const ?_
  intro s hs
  rw [hs, wave_one]; norm_num

/-- Total demand for the exporter's oil: revenue divided by the price below the choke price `4`. -/
noncomputable def dem (p : ℝ) : ℝ := if p ≤ 4 then rev (4 - p) / p else 4 - p

lemma dem_low {p : ℝ} (h : p ≤ 4) : dem p = rev (4 - p) / p := ite_eq_left h

lemma dem_strictAnti : StrictAntiOn dem (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ rev s := fun {s} hs => by
    rw [← rev_zero]; exact rev_strictMono.monotoneOn (mem_Ici.2 le_rfl) hs hs
  rcases le_total b 4 with h | h
  · rw [dem_low h, dem_low (hab.le.trans h), div_lt_div_iff₀ hb ha]
    have h1 : rev (4 - b) < rev (4 - a) := rev_strictMono (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) (by linarith)
    have h2 := nn (s := 4 - b) (by linarith)
    nlinarith
  · rcases h.eq_or_lt with rfl | h
    · rw [dem_low le_rfl, dem_low hab.le, sub_self, rev_zero, zero_div]
      have : rev 0 < rev (4 - a) := rev_strictMono (mem_Ici.2 le_rfl) (by simp only [mem_Ici]; linarith) (by linarith)
      rw [rev_zero] at this
      positivity
    · have hb' : dem b < 0 := by unfold dem; rw [ite_eq_right (not_le.2 h)]; linarith
      rcases le_total a 4 with h' | h'
      · rw [dem_low h']
        exact hb'.trans_le (div_nonneg (nn (by linarith)) ha.le)
      · have ea : dem a = 4 - a := by
          rcases h'.eq_or_lt with e | e
          · rw [← e, dem_low le_rfl, sub_self, rev_zero, zero_div]
          · unfold dem; rw [ite_eq_right (not_le.2 e)]
        have eb : dem b = 4 - b := by unfold dem; rw [ite_eq_right (not_le.2 h)]
        rw [ea, eb]; linarith

lemma dem_contOn : ContinuousOn dem (Icc 1 4) := by
  have : ContinuousOn (fun p : ℝ => rev (4 - p) / p) (Icc 1 4) :=
    (rev_continuous.comp (continuous_const.sub continuous_id)).continuousOn.div continuousOn_id
      fun p hp => by have := hp.1; exact (by linarith : (0:ℝ) < p).ne'
  exact this.congr fun p hp => dem_low hp.2

/-- The utility function `-1/c`, constant relative risk aversion two. -/
noncomputable def crra2 (c : ℝ) : ℝ := -c⁻¹

lemma crra2_mono : StrictMonoOn crra2 (Ioi 0) := by
  intro a ha b _ hab
  unfold crra2
  exact neg_lt_neg ((inv_lt_inv₀ (lt_trans ha hab) ha).2 hab)

lemma crra2_concave : StrictConcaveOn ℝ (Ioi 0) crra2 := by
  have := strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  have h2 := this.neg
  refine h2.congr fun x _ => ?_
  simp [crra2]

lemma crra2_cont : ContinuousOn crra2 (Ioi 0) :=
  (continuousOn_id.inv₀ fun _ hx => (mem_Ioi.1 hx).ne').neg

/-- An increasing continuation utility that is `-1/c` for `c ≥ 1/2`. -/
noncomputable def later1 (c : ℝ) : ℝ := if 1 / 2 ≤ c then crra2 c else 4 * c - 4

lemma later1_mono : StrictMono later1 := by
  intro a b hab
  unfold later1
  by_cases ha : 1 / 2 ≤ a
  · rw [ite_eq_left ha, ite_eq_left (ha.trans hab.le)]
    exact crra2_mono (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hab
  · rw [ite_eq_right ha]
    by_cases hb : 1 / 2 ≤ b
    · rw [ite_eq_left hb]
      have h1 : crra2 (1 / 2) ≤ crra2 b := crra2_mono.monotoneOn (by norm_num) (mem_Ioi.2 (by linarith)) hb
      have h2 : crra2 (1 / 2) = -2 := by unfold crra2; norm_num
      rw [not_le] at ha
      linarith
    · rw [ite_eq_right hb]; linarith

/-- The debtor of the example. -/
noncomputable def endlessDebtor : Debtor where
  y0 := 2
  y1 := 2
  κ := 1
  B := 1
  φ0 := 94 / 75
  φ1 := 9 / 28
  β := 1 / 2
  fl := 1 / 2
  U := crra2
  V := later1

/-- The world economy of the example; `a` sets the capacity of the exporter and nothing else. -/
noncomputable def endless (a : ℝ) : World where
  B := fun z => 5 * min z 1
  E := fun p => dem p - 1
  C := fun _ => 0
  cap := dem (3 - a)
  D := endlessDebtor
  G := fun w => w
  α := 2 / 3
  βh := 1 / 2

lemma endlessDebtor_regular : endlessDebtor.Regular where
  β_pos := by norm_num [endlessDebtor]
  concave := crra2_concave.subset (fun x hx => by
    simp only [endlessDebtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith) (convex_Ici _)
  mono := crra2_mono.mono fun x hx => by
    simp only [endlessDebtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith
  cont := crra2_cont.mono fun x hx => by
    simp only [endlessDebtor, mem_Ici] at hx; simp only [mem_Ioi]; linarith
  mono1 := later1_mono
  floor := by norm_num [endlessDebtor]

/-- The debtor repays exactly when net oil revenue is at most `19/75`; at that value it is indifferent. -/
lemma endless_best {v : ℝ} (hv : 0 ≤ v) (r : Bool) :
    endlessDebtor.Best r (2 + v) ↔ if r then v ≤ 19 / 75 else 19 / 75 ≤ v := by
  have e1 : later1 1 = -1 := by unfold later1 crra2; norm_num
  have e2 : later1 (47 / 28) = -(28 / 47) := by unfold later1 crra2; norm_num
  have ft : endlessDebtor.Feasible true (2 + v) := by
    unfold Debtor.Feasible Debtor.war Debtor.now endlessDebtor; simp only [ite_true]; linarith
  have ff : endlessDebtor.Feasible false (2 + v) := by
    unfold Debtor.Feasible Debtor.war Debtor.now endlessDebtor
    simp only [Bool.false_eq_true, ite_false]; linarith
  have vt : endlessDebtor.value true (2 + v) = -(1 + v)⁻¹ - 1 / 2 := by
    unfold Debtor.value Debtor.war Debtor.now Debtor.later endlessDebtor
    simp only [ite_true]
    rw [show (2:ℝ) - 1 = 1 by norm_num, e1]
    unfold crra2
    rw [show 2 + v - 1 = 1 + v by ring]; ring
  have vf : endlessDebtor.value false (2 + v) = -(56 / 75 + v)⁻¹ - 14 / 47 := by
    unfold Debtor.value Debtor.war Debtor.now Debtor.later endlessDebtor
    simp only [Bool.false_eq_true, ite_false]
    rw [show (2:ℝ) - 9 / 28 = 47 / 28 by norm_num, e2]
    unfold crra2
    rw [show 2 + v - 94 / 75 = 56 / 75 + v by ring]; ring
  have p1 : 0 < 1 + v := by linarith
  have p2 : 0 < 56 / 75 + v := by linarith
  have key : endlessDebtor.value true (2 + v) - endlessDebtor.value false (2 + v)
      = (19 / 75 - v) * (131 / 75 + 19 / 75 + v) * (19 / 94) / ((1 + v) * (56 / 75 + v)) := by
    rw [vt, vf]; field_simp; ring
  have hp : 0 < (131 / 75 + 19 / 75 + v) * (19 / 94) / ((1 + v) * (56 / 75 + v)) := by positivity
  rw [mul_assoc, mul_div_assoc] at key
  unfold Debtor.Best
  cases r
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨-, h⟩
      have := h ft
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hp]
    · intro h
      refine ⟨ff, fun _ => ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h) hp.le]
  · simp only [Bool.not_true, ite_true]
    constructor
    · rintro ⟨-, h⟩
      have := h ff
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hp]
    · intro h
      refine ⟨ft, fun _ => ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h) hp.le]

lemma endless_buys {a p : ℝ} (hp : p < 5) (hp0 : 0 < p) (z : ℝ) : (endless a).Buys p z ↔ z = 1 := by
  unfold World.Buys endless
  constructor
  · rintro ⟨h0, h⟩
    have := h 1 zero_le_one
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

/-- The welfare of the sanctioning country as a function of the gap `s` between choke price and price. -/
noncomputable def gapPay (η s : ℝ) (r : Bool) : ℝ :=
  1 + s + (if r then 1 else 0) - η * ((if r then 1 else 56 / 75) + rev s)

/-- Every play is described by the gap `s ∈ [0, 1 + a]` and the decision of the debtor. -/
lemma endless_play {a : ℝ} (ha1 : a ≤ 1) {q p x z : ℝ} {r : Bool} (h : (endless a).Play q p x z r) :
    ∃ s ∈ Icc 0 (1 + a), (if r then s ≤ 1 else 1 ≤ s) ∧ p * x = rev s ∧
      ∀ η, (endless a).welfare η p x z r = gapPay η s r := by
  obtain ⟨hq, hm, hd⟩ := h
  have hp0 := hm.price
  have hz1 : z ≤ 1 := by
    by_contra hc
    have := hm.buys.2 1 zero_le_one
    simp only [endless, min_self, min_eq_right (not_le.1 hc).le] at this
    nlinarith [not_le.1 hc]
  have hcl : z + (dem p - 1) = x := hm.clear
  have hx0 := hm.quantity.1
  have hxc : x ≤ dem (3 - a) := hm.quantity.2.trans (min_le_right _ _)
  have hp4 : p ≤ 4 := by
    by_contra hc
    have : dem p = 4 - p := ite_eq_right hc
    linarith [not_le.1 hc]
  have hz := (endless_buys (by linarith) hp0 z).1 hm.buys
  have hx : dem p = x := by rw [hz] at hcl; linarith
  have hpl : 3 - a ≤ p := by
    by_contra hc
    have := dem_strictAnti (mem_Ioi.2 hp0) (mem_Ioi.2 (by linarith)) (not_le.1 hc)
    linarith
  have hr : p * x = rev (4 - p) := by rw [← hx, dem_low hp4]; field_simp
  have hs0 : 0 ≤ rev (4 - p) := by
    rw [← rev_zero]; exact rev_strictMono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)
  have hone : rev 1 = 19 / 75 := by rw [rev_low le_rfl, wave_one]
  refine ⟨4 - p, ⟨by linarith, by linarith⟩, ?_, hr, fun η => ?_⟩
  · have hd' : endlessDebtor.Best r (2 + (p * x - 0)) := hd
    rw [sub_zero, hr, endless_best hs0, ← hone] at hd'
    cases r
    · simp only [Bool.false_eq_true, ite_false] at hd' ⊢
      exact (rev_strictMono.le_iff_le (mem_Ici.2 zero_le_one) (mem_Ici.2 (by linarith))).1 hd'
    · simp only [ite_true] at hd' ⊢
      exact (rev_strictMono.le_iff_le (mem_Ici.2 (by linarith)) (mem_Ici.2 zero_le_one)).1 hd'
  · have hc : (endless a).claims = 1 := by unfold World.claims endless endlessDebtor; norm_num
    unfold World.welfare gapPay
    rw [hc, hz]
    show 5 * min 1 1 - p * 1 + _ - η * (endlessDebtor.war r (2 + (p * x - 0))) = _
    rw [sub_zero, hr, min_self]
    cases r <;> simp only [Debtor.war, Debtor.now, endlessDebtor, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- Conversely every such gap is reached by some limit. -/
lemma endless_reach {a : ℝ} (ha1 : a ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 (1 + a)) {r : Bool}
    (hr : if r then s ≤ 1 else 1 ≤ s) :
    ∃ q p x z, (endless a).Play q p x z r ∧ ∀ η, (endless a).welfare η p x z r = gapPay η s r := by
  have hp0 : 0 < 4 - s := by linarith [hs.2]
  have hp4 : 4 - s ≤ 4 := by linarith [hs.1]
  have hs0 : 0 ≤ rev s := by
    rw [← rev_zero]; exact rev_strictMono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1) hs.1
  have hd0 : 0 ≤ dem (4 - s) := by
    rw [dem_low hp4, sub_sub_cancel]; positivity
  have hdc : dem (4 - s) ≤ dem (3 - a) :=
    dem_strictAnti.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 hp0) (by linarith [hs.2])
  have hr' : (4 - s) * dem (4 - s) = rev s := by rw [dem_low hp4, sub_sub_cancel]; field_simp
  have hone : rev 1 = 19 / 75 := by rw [rev_low le_rfl, wave_one]
  have hplay : (endless a).Play (dem (4 - s)) (4 - s) (dem (4 - s)) 1 r := by
    refine ⟨hd0, ⟨hp0, ⟨hd0, le_min le_rfl hdc⟩, fun x' hx' => ?_, (endless_buys (by linarith) hp0 1).2 rfl, ?_⟩, ?_⟩
    · show (4 - s) * x' - 0 ≤ (4 - s) * dem (4 - s) - 0
      have := hx'.2.trans (min_le_left _ _)
      nlinarith
    · show 1 + (dem (4 - s) - 1) = dem (4 - s); ring
    · show endlessDebtor.Best r (2 + ((4 - s) * dem (4 - s) - 0))
      rw [sub_zero, hr', endless_best hs0, ← hone]
      cases r
      · simp only [Bool.false_eq_true, ite_false] at hr ⊢
        exact rev_strictMono.monotoneOn (mem_Ici.2 zero_le_one) (mem_Ici.2 hs.1) hr
      · simp only [ite_true] at hr ⊢
        exact rev_strictMono.monotoneOn (mem_Ici.2 hs.1) (mem_Ici.2 zero_le_one) hr
  refine ⟨_, _, _, _, hplay, fun η => ?_⟩
  have hc : (endless a).claims = 1 := by unfold World.claims endless endlessDebtor; norm_num
  unfold World.welfare gapPay
  rw [hc]
  show 5 * min 1 1 - (4 - s) * 1 + _ - η * (endlessDebtor.war r (2 + ((4 - s) * dem (4 - s) - 0))) = _
  rw [sub_zero, hr', min_self]
  cases r <;> simp only [Debtor.war, Debtor.now, endlessDebtor, Bool.false_eq_true, ite_false, ite_true] <;> ring

lemma endless_regular {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (endless a).Regular (3 - a) (dem (3 - a)) 1 := by
  have hp0 : 0 < 3 - a := by linarith
  have hd0 : 0 ≤ dem (3 - a) := by
    have h4 : dem 4 = 0 := by rw [dem_low le_rfl, sub_self, rev_zero, zero_div]
    rw [← h4]
    exact dem_strictAnti.antitoneOn (mem_Ioi.2 hp0) (mem_Ioi.2 (by norm_num)) (by linarith)
  refine ⟨endlessDebtor_regular, convexOn_const 0 (convex_Icc _ _), continuousOn_const, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp p' hp' h
    show dem p' - 1 < dem p - 1
    linarith [dem_strictAnti hp hp' h]
  · refine ⟨hp0, ⟨hd0, (le_min le_rfl le_rfl)⟩, fun x' hx' => ?_, (endless_buys (by linarith) hp0 1).2 rfl, ?_⟩
    · show (3 - a) * x' - 0 ≤ (3 - a) * dem (3 - a) - 0
      have := hx'.2.trans (min_le_left _ _)
      change x' ≤ dem (3 - a) at this
      nlinarith
    · show 1 + (dem (3 - a) - 1) = dem (3 - a); ring
  · intro z hz; exact (endless_buys (by linarith) hp0 z).1 hz
  · intro p hp
    by_cases h : p < 5
    · exact ⟨1, (endless_buys h hp 1).2 rfl⟩
    · refine ⟨0, le_rfl, fun z' hz' => ?_⟩
      show 5 * min z' 1 - p * z' ≤ 5 * min 0 1 - p * 0
      rw [min_eq_left zero_le_one]
      have := min_le_left z' 1
      nlinarith [not_lt.1 h]
  · intro x hx
    have h4 : dem 4 = 0 := by rw [dem_low le_rfl, sub_self, rev_zero, zero_div]
    have hc : ContinuousOn dem (Icc (3 - a) 4) := dem_contOn.mono (Icc_subset_Icc_left (by linarith))
    have := intermediate_value_Icc' (by linarith : 3 - a ≤ 4) hc
    rw [h4] at this
    obtain ⟨p, hp, e⟩ := this hx
    have hpp : 0 < p := by linarith [hp.1]
    refine ⟨p, 1, hpp, (endless_buys (by linarith [hp.2]) hpp 1).2 rfl, ?_⟩
    show 1 + (dem p - 1) = x
    rw [e]; ring
  · exact monotone_id
  · norm_num [endless]
  · norm_num [endless, endlessDebtor]

lemma gapPay_default {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    gapPay η (1 + t) false = 2 - η + 1 / η - η / 4 * (t - 2 / η) ^ 2 := by
  unfold gapPay
  rw [rev_high (by linarith)]
  simp only [Bool.false_eq_true, ite_false]
  field_simp; ring

lemma gapPay_repay {η s : ℝ} (hη : 0 < η) (hs : s ≤ 1) :
    gapPay η s true = 2 - η + 1 / η - η * ((s - 2 / η) ^ 2 / 4 + ripple s) := by
  unfold gapPay
  rw [rev_low hs, wave]
  simp only [ite_true]
  field_simp; ring

/-- At integer weights `k ≥ 2 / a` the debtor is never indifferent under an optimal limit. The rule for
breaking ties of the debtor is therefore irrelevant for `endless_changes`. -/
lemma endless_no_ties {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {k : ℕ} (hk : 2 / a ≤ k) {q p x z : ℝ} {r : Bool}
    (ho : (endless a).Opt k q p x z r) :
    ¬ (endless a).D.Best (!r) ((endless a).D.y0 + (p * x - (endless a).C x)) := by
  have hka : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hkn : 0 < k := by exact_mod_cast hka
  have h2k : 2 / (k : ℝ) ≤ a := by rw [div_le_iff₀ hka]; rw [div_le_iff₀ ha] at hk; linarith
  have h2k0 : 0 < 2 / (k : ℝ) := by positivity
  have hone : rev 1 = 19 / 75 := by rw [rev_low le_rfl, wave_one]
  obtain ⟨hp, hb⟩ := ho
  obtain ⟨s, hs, c, e, hw⟩ := endless_play ha1 hp
  have hs0 : 0 ≤ rev s := by
    rw [← rev_zero]; exact rev_strictMono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1) hs.1
  -- the default play at the gap `1 + 2 / k` is a lower bound for the optimal value
  have hD : gapPay k (1 + 2 / k) false = 2 - k + 1 / (k : ℝ) := by
    rw [gapPay_default hka h2k0.le, sub_self]; ring
  obtain ⟨q', p', x', z', hp', hw'⟩ := endless_reach ha1 (s := 1 + 2 / (k : ℝ)) (r := false)
    ⟨by linarith, by linarith⟩ (by simp only [Bool.false_eq_true, ite_false]; linarith)
  have low := hb _ _ _ _ _ hp'
  rw [hw, hw', hD] at low
  have hne : s ≠ 1 := by
    rintro rfl
    cases r
    · have := gapPay_default (t := 0) hka le_rfl
      rw [add_zero] at this
      rw [this] at low
      have : 0 < (k : ℝ) / 4 * (0 - 2 / k) ^ 2 := by
        have : (0 - 2 / (k : ℝ)) ≠ 0 := by rw [zero_sub]; exact neg_ne_zero.2 h2k0.ne'
        positivity
      linarith
    · rw [gapPay_repay hka le_rfl] at low
      have h1 : ripple 1 = 1 / 300 := by
        have := ripple_at (k := 2) (by norm_num)
        norm_num at this
        exact this
      rw [h1] at low
      have : 0 < (k : ℝ) * ((1 - 2 / k) ^ 2 / 4 + 1 / 300) := by positivity
      linarith
  show ¬ endlessDebtor.Best (!r) (2 + (p * x - 0))
  rw [sub_zero, e, endless_best hs0, ← hone]
  cases r
  · simp only [Bool.false_eq_true, ite_false] at c
    simp only [Bool.not_false, ite_true, not_le]
    exact rev_strictMono (mem_Ici.2 zero_le_one) (mem_Ici.2 hs.1) (lt_of_le_of_ne c (Ne.symm hne))
  · simp only [ite_true] at c
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, not_le]
    exact rev_strictMono (mem_Ici.2 hs.1) (mem_Ici.2 zero_le_one) (lt_of_le_of_ne c hne)

/-- The facts about `endless a` behind `endless_changes`. -/
lemma endless_facts {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (endless a).Regular (3 - a) (dem (3 - a)) 1 ∧ (endless a).D.κ < (endless a).D.φ0 ∧ (endless a).D.φ1 < (endless a).D.B ∧ 0 < (endless a).claims ∧
      (∀ w, (endless a).G w = w) ∧
      ¬ (endless a).D.Best true ((endless a).D.y0 + ((3 - a) * dem (3 - a) - (endless a).C (dem (3 - a)))) ∧
      (∀ q p x z r, (endless a).Play q p x z r → 0 ≤ p * x - (endless a).C x ∧
        p * x - (endless a).C x ≤ ((endless a).D.φ0 - (endless a).D.κ) + a ^ 2 / 4) ∧
      ∀ k : ℕ, 2 / a ≤ k → (Even k → (endless a).Only k false) ∧ (Odd k → (endless a).Only k true) ∧
        ∀ q p x z r, (endless a).Opt k q p x z r → ¬ (endless a).D.Best (!r) ((endless a).D.y0 + (p * x - (endless a).C x)) := by
  have hone : rev 1 = 19 / 75 := by rw [rev_low le_rfl, wave_one]
  have hfree : (3 - a) * dem (3 - a) = 19 / 75 + a ^ 2 / 4 := by
    rw [dem_low (by linarith), show 4 - (3 - a) = 1 + a by ring, rev_high (by linarith)]
    have : (3 - a) ≠ 0 := by linarith
    field_simp; ring
  have hκ : (endless a).D.φ0 - (endless a).D.κ = 19 / 75 := by norm_num [endless, endlessDebtor]
  refine ⟨endless_regular ha ha1, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · norm_num [endless, endlessDebtor]
  · norm_num [endless, endlessDebtor]
  · norm_num [World.claims, endless, endlessDebtor]
  · show ¬ endlessDebtor.Best true (2 + ((3 - a) * dem (3 - a) - 0))
    rw [sub_zero, hfree, endless_best (by positivity)]
    simp only [ite_true, not_le]
    have : 0 < a ^ 2 := by positivity
    linarith
  · intro q p x z r h
    obtain ⟨s, hs, -, e, -⟩ := endless_play ha1 h
    have hC : (endless a).C x = 0 := rfl
    rw [hC, sub_zero, e, hκ]
    constructor
    · rw [← rev_zero]; exact rev_strictMono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1) hs.1
    · have := rev_strictMono.monotoneOn (mem_Ici.2 hs.1) (mem_Ici.2 (by linarith)) hs.2
      rw [rev_high (by linarith : (1:ℝ) ≤ 1 + a)] at this
      convert this using 2; ring
  · intro k hk
    have hka : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    have hkn : 0 < k := by exact_mod_cast hka
    have h2k : 2 / (k : ℝ) ≤ a := by rw [div_le_iff₀ hka]; rw [div_le_iff₀ ha] at hk; linarith
    have h2k0 : 0 < 2 / (k : ℝ) := by positivity
    -- the best default play is the gap `1 + 2 / k`
    have D : ∀ s ∈ Icc 0 (1 + a), 1 ≤ s → gapPay k s false ≤ 2 - k + 1 / (k : ℝ) := by
      intro s _ h1
      have := gapPay_default (t := s - 1) hka (by linarith)
      rw [show 1 + (s - 1) = s by ring] at this
      rw [this]
      have : 0 ≤ (k : ℝ) / 4 * (s - 1 - 2 / k) ^ 2 := by positivity
      linarith
    refine ⟨fun he => ?_, fun ho => ?_, fun q p x z r ho => endless_no_ties ha ha1 hk ho⟩
    · have R : ∀ s ∈ Icc 0 (1 + a), s ≤ 1 → gapPay k s true < 2 - k + 1 / (k : ℝ) := by
        intro s hs h1
        rw [gapPay_repay hka h1]
        have := mul_pos hka (ripple_even hkn he hs.1 h1)
        linarith
      have hD : gapPay k (1 + 2 / k) false = 2 - k + 1 / (k : ℝ) := by
        rw [gapPay_default hka h2k0.le, sub_self]; ring
      obtain ⟨q, p, x, z, hp, hw⟩ := endless_reach ha1 (s := 1 + 2 / (k : ℝ)) (r := false)
        ⟨by linarith, by linarith⟩ (by simp only [Bool.false_eq_true, ite_false]; linarith)
      have all : ∀ q' p' x' z' r', (endless a).Play q' p' x' z' r' →
          (endless a).welfare k p' x' z' r' ≤ 2 - k + 1 / (k : ℝ) ∧
          (r' = true → (endless a).welfare k p' x' z' r' < 2 - k + 1 / (k : ℝ)) := by
        intro q' p' x' z' r' h'
        obtain ⟨s, hs, c, -, e⟩ := endless_play ha1 h'
        rw [e]
        cases r'
        · simp only [Bool.false_eq_true, ite_false] at c
          exact ⟨D s hs c, fun h => absurd h (by decide)⟩
        · simp only [ite_true] at c
          exact ⟨(R s hs c).le, fun _ => R s hs c⟩
      refine ⟨⟨q, p, x, z, hp, fun q' p' x' z' r' h' => ?_⟩, ?_⟩
      · rw [hw, hD]; exact (all _ _ _ _ _ h').1
      · rintro ⟨q', p', x', z', h', hb⟩
        have := hb _ _ _ _ _ hp
        rw [hw, hD] at this
        exact absurd ((all _ _ _ _ _ h').2 rfl) (not_lt.2 this)
    · -- repayment does better already at the gap `2 / k`; its best gap exists by compactness
      have hr1 : 2 / (k : ℝ) ≤ 1 := h2k.trans ha1
      have hR : 2 - k + 1 / (k : ℝ) < gapPay k (2 / k) true := by
        rw [gapPay_repay hka hr1, ripple_at hkn, ho.neg_one_pow, sub_self]
        have : 0 < (k : ℝ) * ((2 / (k : ℝ)) ^ 4 / 300) := by positivity
        nlinarith
      have hcont : ContinuousOn (fun s => gapPay k s true) (Icc 0 1) := by
        unfold gapPay
        exact ((continuous_const.add continuous_id).add continuous_const |>.sub
          (continuous_const.mul (continuous_const.add rev_continuous))).continuousOn
      obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
      have hbest : gapPay k (2 / k) true ≤ gapPay k s0 true := hmax ⟨h2k0.le, hr1⟩
      obtain ⟨q, p, x, z, hp, hw⟩ := endless_reach ha1 (s := s0) (r := true)
        ⟨hs0.1, hs0.2.trans (by linarith)⟩ (by simp only [ite_true]; exact hs0.2)
      refine ⟨⟨q, p, x, z, hp, fun q' p' x' z' r' h' => ?_⟩, ?_⟩
      · obtain ⟨s, hs, c, -, e⟩ := endless_play ha1 h'
        rw [e, hw]
        cases r'
        · simp only [Bool.false_eq_true, ite_false] at c
          exact (D s hs c).trans (hR.le.trans hbest)
        · simp only [ite_true] at c
          exact hmax ⟨hs.1, c⟩
      · rintro ⟨q', p', x', z', h', hb⟩
        have := hb _ _ _ _ _ hp
        obtain ⟨s, hs, c, -, e⟩ := endless_play ha1 h'
        rw [e, hw] at this
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at c this
        linarith [D s hs c]

/-- **Infinitely many changes in one economy.** For every `a ∈ (0, 1]` there is a world economy with the
following properties. All standing assumptions hold. Default costs more at date 0 than the payment due,
the debt due later exceeds the later cost of default, the sanctioning country holds claims, damage is
proportional to the resources left, and without
sanctions the debtor defaults and has no other optimal decision. Net oil revenue never leaves the interval from zero to
`(φ0 - κ) + a² / 4`. For every integer weight `η = k ≥ 2 / a` there is a globally optimal export limit,
and all optimal limits lead to default if `k` is even and to repayment if `k` is odd; the debtor is not
indifferent under any of them. -/
theorem endless_changes {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.D.κ < W.D.φ0 ∧ W.D.φ1 < W.D.B ∧ 0 < W.claims ∧ (∀ w, W.G w = w) ∧
      ¬ W.D.Best true (W.D.y0 + (pf * xf - W.C xf)) ∧
      (∀ q p x z r, W.Play q p x z r → 0 ≤ p * x - W.C x ∧ p * x - W.C x ≤ (W.D.φ0 - W.D.κ) + a ^ 2 / 4) ∧
      ∀ k : ℕ, 2 / a ≤ k → (Even k → W.Only k false) ∧ (Odd k → W.Only k true) ∧
        ∀ q p x z r, W.Opt k q p x z r → ¬ W.D.Best (!r) (W.D.y0 + (p * x - W.C x)) :=
  ⟨endless a, 3 - a, dem (3 - a), 1, endless_facts ha ha1⟩

end QR01
