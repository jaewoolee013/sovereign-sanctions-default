import QR02World
open Set
namespace QR01

/-- The missing default point is beaten by a feasible strict default at every finite weight. -/
theorem gap_escape {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a) :
    ∃ t ∈ Ioc (0 : ℝ) a, gapPay η 1 false < gapPay η (1+t) false := by
  let t := min a (1 / (1 + η))
  have ht : 0 < t := lt_min ha (by positivity)
  have hb : t * (1+η) ≤ 1 := (le_div_iff₀ (by linarith : 0 < 1+η)).mp (min_le_right _ _)
  refine ⟨t, ⟨ht,min_le_left _ _⟩, ?_⟩
  unfold gapPay
  rw [rev_high le_rfl,rev_high (show 1 ≤ 1+t by linarith)]
  simp only [Bool.false_eq_true, ite_false]
  nlinarith [mul_le_mul_of_nonneg_right hb ht.le, sq_nonneg t]

theorem endless_all_admissible {a η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hη : 0 ≤ η)
    {q p x z : ℝ} {r : Bool} (ho : (endless a).Opt η q p x z r) :
    (endless a).OptT η q p x z r := by
  refine ⟨⟨ho.1,fun e hR => ?_⟩,fun _ _ _ _ _ hp => ho.2 _ _ _ _ _ hp.1⟩
  subst r
  obtain ⟨s, hs, hsD, hx, hp⟩ := endless_play ha1 ho.1
  have hsD : 1 ≤ s := hsD
  have hR' : endlessDebtor.Best true (2 + (p*x - 0)) := hR
  rw [sub_zero, hx] at hR'
  have hn : 0 ≤ rev s := rev_zero ▸
    (show rev 0 ≤ rev s from rev_strictMono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1) hs.1)
  have hle : rev s ≤ 19/75 := (endless_best hn true).mp hR'
  have h1 : rev 1 = 19 / 75 := by rw [rev_low le_rfl, wave_one]
  have he : s = 1 := le_antisymm (le_of_not_gt fun hgt =>
    (not_lt_of_ge (hle.trans h1.ge)) (rev_strictMono (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hs.1) hgt)) hsD
  subst s
  obtain ⟨t, ht, hb⟩ := gap_escape hη ha
  obtain ⟨q',p',x',z',hp',hv⟩ := endless_reach ha1 (s := 1+t) (r := false)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (show 1 ≤ 1+t by linarith [ht.1])
  have hc := ho.2 _ _ _ _ _ hp'
  rw [hp η,hv η] at hc
  exact not_lt.mpr hc hb

theorem endless_all_eta {a η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hη : 0 ≤ η) :
    (∃ r q p x z, (endless a).OptT η q p x z r) ∧
    ∀ r q p x z, (endless a).OptT η q p x z r ↔ (endless a).Opt η q p x z r := by
  have hh := World.exists_sanction (endless_regular ha ha1) (show Continuous (endless a).G from continuous_id) hη
  obtain ⟨s,q,p,x,z,ho⟩ : ∃ s q p x z, (endless a).Opt η q p x z s :=
    hh.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have ht := endless_all_admissible ha ha1 hη ho
  refine ⟨⟨s,q,p,x,z,ht⟩,fun r q' p' x' z' => ⟨fun h => ?_, endless_all_admissible ha ha1 hη⟩⟩
  exact ⟨h.1.1,fun _ _ _ _ _ h' => (ho.2 _ _ _ _ _ h').trans (h.2 _ _ _ _ _ ht.1)⟩

theorem endless_sharp {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ η : ℝ, 0 ≤ η → ∃ r q p x z, (endless a).OptT η q p x z r) ∧
    (∀ k : ℕ, 2/a ≤ k → (Even k → (endless a).OnlyT k false) ∧ (Odd k → (endless a).OnlyT k true)) ∧
    ∀ n : ℕ, Changes (endless a).OnlyT n false := by
  have kstep : ∀ k : ℕ, 2/a ≤ k → (Even k → (endless a).OnlyT k false) ∧
      (Odd k → (endless a).OnlyT k true) := by
    intro k hk
    obtain ⟨he,ho,hn⟩ := (endless_facts ha ha1).2.2.2.2.2.2.2 k hk
    exact ⟨fun e => World.onlyT_of hn (he e),fun e => World.onlyT_of hn (ho e)⟩
  refine ⟨fun η he => (endless_all_eta ha ha1 he).1,kstep,fun n => ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (2 / a)
  refine ⟨fun i => ↑(2*K+i : ℕ),fun i j h _ => by dsimp; exact_mod_cast Nat.add_lt_add_left h (2*K),
    by positivity,fun i _ => ?_⟩
  have hi : 2/a ≤ ↑(2*K+i : ℕ) := hK.le.trans (by exact_mod_cast (show K ≤ 2*K+i by omega))
  rcases Nat.even_or_odd i with e|e
  · rw [ite_eq_left e]
    exact (kstep _ hi).1 ((even_two_mul K).add e)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr e)]
    exact (kstep _ hi).2 ((even_two_mul K).add_odd e)
end QR01
