import QR02OilExample
import QR02SwitchRise

/-!
A comparison with the same domestic oil market and debtor. For affine damage the
last default optimum disappears under priority. With a zero right derivative at
the threshold every optimum survives, at every weight, and both games switch
exactly three times.
-/
noncomputable section
open Set QR01 QR02.Switch
namespace QR02.Oil.Ex

lemma d2 (G : ℝ → ℝ) : (g G).Adm 2 false :=
  (admD G).mpr (by constructor <;> norm_num)
lemma r2 (G : ℝ → ℝ) : (g G).Adm 2 true :=
  (admR G).mpr (by constructor <;> norm_num)
lemma d4 (G : ℝ → ℝ) : (g G).Adm 4 false :=
  (admD G).mpr (by constructor <;> norm_num)
lemma r0 (G : ℝ → ℝ) : (g G).Adm 0 true :=
  (admR G).mpr (by constructor <;> norm_num)

lemma priority_of_adm {G : ℝ → ℝ} (hm : Monotone G)
    {η x : ℝ} {r : Bool} (ho : (g G).Opt η x r) (ha : (g G).AdmT x r) :
    (g G).OptT η x r :=
  ⟨ha,fun _ _ h => ho.2 _ _ (Game.admT_adm (regular G hm) h)⟩

lemma priority_to_optimistic {G : ℝ → ℝ} (hm : Monotone G) (hc : Continuous G)
    {η x : ℝ} {r : Bool} (hη : 0 ≤ η) (ho : (g G).OptT η x r) :
    (g G).Opt η x r :=
  Game.optT_to_opt_free_D (regular G hm) (scont G) hc (freeD G) hη ho

lemma linOpt {η x : ℝ} {r : Bool} (hη : 0 ≤ η) (h : (g id).Adm x r)
    (ha : 13/4-31*η ≤ (g id).pay η x r) (hb : 17/4-58*η ≤ (g id).pay η x r)
    (hc : 1-28*η ≤ (g id).pay η x r) (hd : 4-44*η ≤ (g id).pay η x r) :
    (g id).Opt η x r := by
  refine ⟨h,fun y s hs => ?_⟩
  cases s
  · exact Dle id (fun _ => le_rfl) hη hs hc hd
  · exact Rle id (fun _ => le_rfl) hη hs ha hb

lemma idR2 {η : ℝ} (hη : 0 ≤ η) (h : η ≤ 1/56) : (g id).Opt η 2 true := by
  apply linOpt hη (r2 id) <;> rw [payR, revenue_eq] <;> simp only [id_eq] <;> linarith

lemma idD4 {η : ℝ} (h : 1/56 ≤ η) (h' : η ≤ 3/52) : (g id).Opt η 4 false := by
  apply linOpt (by linarith : 0 ≤ η) (d4 id) <;>
    rw [payD, revenue_eq] <;> simp only [id_eq] <;> linarith

lemma idR0 {η : ℝ} (h : 3/52 ≤ η) (h' : η ≤ 3/4) : (g id).Opt η 0 true := by
  apply linOpt (by linarith : 0 ≤ η) (r0 id) <;>
    rw [payR, revenue_eq] <;> simp only [id_eq] <;> linarith

lemma idD2 {η : ℝ} (h : 3/4 ≤ η) : (g id).Opt η 2 false := by
  apply linOpt (by linarith : 0 ≤ η) (d2 id) <;>
    rw [payD, revenue_eq] <;> simp only [id_eq] <;> linarith

theorem linear_outR {η : ℝ} (hη : 0 ≤ η) :
    (g id).Out η true ↔ η ≤ 1/56 ∨ (3/52 ≤ η ∧ η ≤ 3/4) := by
  constructor
  · rintro ⟨x,hx⟩
    have k := Rle id (fun _ => le_rfl) hη hx.1
      (le_max_left _ (17/4-58*η)) (le_max_right _ _)
    have h2 := hx.2 _ _ (d2 id)
    have h4 := hx.2 _ _ (d4 id)
    rw [payD,revenue_eq] at h2 h4
    simp only [id_eq] at h2 h4
    rw [max_def] at k
    split at k
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith,by linarith⟩
  · rintro (h|⟨h,h'⟩)
    · exact ⟨2,idR2 hη h⟩
    · exact ⟨0,idR0 h h'⟩

theorem linear_outD {η : ℝ} (hη : 0 ≤ η) :
    (g id).Out η false ↔ (1/56 ≤ η ∧ η ≤ 3/52) ∨ 3/4 ≤ η := by
  constructor
  · rintro ⟨x,hx⟩
    have k := Dle id (fun _ => le_rfl) hη hx.1
      (le_max_left _ (4-44*η)) (le_max_right _ _)
    have h2 := hx.2 _ _ (r2 id)
    have h0 := hx.2 _ _ (r0 id)
    rw [payR,revenue_eq] at h2 h0
    simp only [id_eq] at h2 h0
    rw [max_def] at k
    split at k
    · exact .inl ⟨by linarith,by linarith⟩
    · exact .inr (by linarith)
  · rintro (⟨h,h'⟩|h)
    · exact ⟨4,idD4 h h'⟩
    · exact ⟨2,idD2 h⟩

theorem linear_outRT {η : ℝ} (hη : 0 ≤ η) :
    (g id).OutT η true ↔ η ≤ 1/56 ∨ (3/52 ≤ η ∧ η ≤ 3/4) := by
  rw [← linear_outR hη]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,priority_to_optimistic monotone_id continuous_id hη hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,priority_of_adm monotone_id hx hx.1⟩

theorem linear_outDT {η : ℝ} (hη : 0 ≤ η) :
    (g id).OutT η false ↔ 1/56 ≤ η ∧ η ≤ 3/52 := by
  constructor
  · rintro ⟨x,hx⟩
    have ho := priority_to_optimistic monotone_id continuous_id hη hx
    rcases (linear_outD hη).mp ⟨_,ho⟩ with h|h
    · exact h
    have k := Dlt id (fun _ => le_rfl) hη hx.1 le_rfl (by linarith)
    have h2 := ho.2 _ _ (d2 id)
    rw [payD,revenue_eq] at h2
    simp only [id_eq] at h2
    linarith
  · rintro ⟨h,h'⟩
    exact ⟨_,priority_of_adm monotone_id (idD4 h h') ((admDT id).mpr (by constructor <;> norm_num))⟩

theorem linear_exists_iff {η : ℝ} (hη : 0 ≤ η) : (g id).ExistsT η ↔ η ≤ 3/4 := by
  constructor
  · rintro ⟨r,hr⟩
    cases r
    · linarith [(linear_outDT hη).mp hr]
    · rcases (linear_outRT hη).mp hr with h|h <;> linarith
  · intro h
    rcases le_total η (1/56) with h1|h1
    · exact ⟨true,(linear_outRT hη).mpr (.inl h1)⟩
    rcases le_total η (3/52) with h2|h2
    · exact ⟨false,(linear_outDT hη).mpr ⟨h1,h2⟩⟩
    exact ⟨true,(linear_outRT hη).mpr (.inr ⟨h2,h⟩)⟩

theorem linear_gap {η : ℝ} (h : 3/4 < η) : ¬ (g id).ExistsT η :=
  fun e => h.not_ge ((linear_exists_iff (by linarith)).mp e)

theorem linear_exact : Exactly (g id).Only 3 :=
  exact_of_oriented linear_changes
    (Game.no_four_from_default (regular id monotone_id) (shape id) (sooner id) (freeD id))

theorem linear_exactT : Exactly (g id).OnlyT 2 := by
  have hr : (g id).OnlyT 0 true := by
    rw [Game.OnlyT, Bool.not_true,linear_outRT le_rfl,linear_outDT le_rfl]
    norm_num
  have hd : (g id).OnlyT (1/25) false := by
    rw [Game.OnlyT, Bool.not_false,linear_outRT (by norm_num),linear_outDT (by norm_num)]
    norm_num
  have hr' : (g id).OnlyT (1/5) true := by
    rw [Game.OnlyT, Bool.not_true,linear_outRT (by norm_num),linear_outDT (by norm_num)]
    norm_num
  apply exact_of_oriented (changes_two (a := 0) (b := 1/25) (c := 1/5)
    le_rfl (by norm_num) (by norm_num) hr hd hr')
  rintro ⟨η, hm, h0, ho⟩
  have h01 := hm 0 1 (by decide) (by decide)
  have h12 := hm 1 2 (by decide) (by decide)
  have hD0 : (g id).OnlyT (η 0) false := by simpa using ho 0 (by decide)
  have hR : (g id).OnlyT (η 1) true := by simpa using ho 1 (by decide)
  have hD2 : (g id).OnlyT (η 2) false := by simpa using ho 2 (by decide)
  have k0 := (linear_outDT h0).mp hD0.1
  have k2 := (linear_outDT (by linarith : 0 ≤ η 2)).mp hD2.1
  exact hR.2 ((linear_outDT (by linarith : 0 ≤ η 1)).mpr ⟨by linarith,by linarith⟩)

lemma step_gain {s : ℝ} (hs : 0 < s) (hu : s ≤ 1/11) :
    0 < w.revenue (2+s)-27 ∧ w.revenue (2+s)-27 ≤ 11*s ∧
      s ≤ w.surplus (2+s)-1 := by
  rw [revenue_eq,surplus_eq]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem edge_rise (G : ℝ → ℝ) : (g G).EdgeRise := by
  intro x hd hr
  have hx : x = 2 := le_antisymm ((admR G).mp hr).2 ((admD G).mp hd).1
  subst x
  refine ⟨11,by norm_num,fun ε hε => ?_⟩
  let s : ℝ := min (ε/22) (1/11)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hu : s ≤ 1/11 := min_le_right _ _
  have he : s ≤ ε/22 := min_le_left _ _
  obtain ⟨h1,h2,h3⟩ := step_gain hs hu
  have hr2 : w.revenue 2 = 27 := by norm_num [revenue_eq]
  have hs2 : w.surplus 2 = 1 := by norm_num [surplus_eq]
  have hm : 2+s ∈ Icc 0 w.xf := by rw [xf_eq]; constructor <;> linarith
  refine ⟨2+s,hm,?_⟩
  change w.revenue 2 < w.revenue (2+s) ∧ w.revenue (2+s) < w.revenue 2 + ε ∧
    w.revenue (2+s) - w.revenue 2 ≤ 11 * (w.surplus (2+s) - w.surplus 2)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma bent_strict : StrictMono b := bump_strictMono _
lemma bent_cont : Continuous b := bump_continuous _
lemma bent_regular : (g b).Regular := regular b bent_strict.monotone

theorem improve {η : ℝ} (hη : 0 ≤ η) :
    ∃ y, (g b).AdmT y false ∧ (g b).pay η 2 false < (g b).pay η y false := by
  let s := 1 / (121*(η+1))
  have hs : 0 < s := by unfold s; positivity
  have hu : s ≤ 1/11 := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he : s*(121*(η+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨h1,h2,h3⟩ := step_gain hs hu
  rw [surplus_eq] at h3
  have h4 : 1+w.revenue (2+s) ≤ 28+1 := by linarith
  refine ⟨2+s,(admDT b).mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [payD,payD,show w.revenue 2 = 27 by norm_num [revenue_eq],show (1:ℝ)+27=28 by norm_num]
  unfold b
  rw [bump_mid le_rfl (by norm_num),bump_mid (by linarith : 28 ≤ 1+w.revenue (2+s)) h4]
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 2) hη
  nlinarith only [hk,hs,h3,sq_pos_of_pos hs,congrArg (fun t : ℝ => t*s) he]

theorem bent_opt_iff {η x : ℝ} {r : Bool} (hη : 0 ≤ η) :
    (g b).OptT η x r ↔ (g b).Opt η x r := by
  refine ⟨priority_to_optimistic bent_strict.monotone bent_cont hη,fun h => ?_⟩
  apply priority_of_adm bent_strict.monotone h
  cases r
  · obtain ⟨hx,hy⟩ := (admD b).mp h.1
    have hn : x ≠ 2 := by
      intro e
      subst x
      obtain ⟨y,ha,hk⟩ := improve hη
      exact hk.not_ge (h.2 y false (Game.admT_adm bent_regular ha))
    exact (admDT b).mpr ⟨lt_of_le_of_ne hx (Ne.symm hn),hy⟩
  · exact h.1

theorem bent_exists {η : ℝ} (hη : 0 ≤ η) : (g b).ExistsT η := by
  rcases Game.exists_opt bent_regular (scont b) bent_cont hη with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact ⟨true,x,(bent_opt_iff hη).mpr hx⟩
  · exact ⟨false,x,(bent_opt_iff hη).mpr hx⟩

theorem bent_only_iff {η : ℝ} {r : Bool} (hη : 0 ≤ η) :
    (g b).OnlyT η r ↔ (g b).Only η r := by
  simp only [Game.OnlyT,Game.OutT,Game.Only,Game.Out,bent_opt_iff hη]

theorem bent_switches {n : ℕ} {r : Bool} :
    Changes (g b).OnlyT n r ↔ Changes (g b).Only n r := by
  constructor
  · rintro ⟨η,hm,h0,ho⟩
    refine ⟨η,hm,h0,fun i hi => ?_⟩
    have he : 0 ≤ η i := by
      rcases Nat.eq_zero_or_pos i with e|e
      · rwa [e]
      exact h0.trans (hm 0 _ e hi).le
    exact (bent_only_iff he).mp (ho i hi)
  · rintro ⟨η,hm,h0,ho⟩
    refine ⟨η,hm,h0,fun i hi => ?_⟩
    have he : 0 ≤ η i := by
      rcases Nat.eq_zero_or_pos i with e|e
      · rwa [e]
      exact h0.trans (hm 0 _ e hi).le
    exact (bent_only_iff he).mpr (ho i hi)

theorem bent_changesT : Changes (g b).OnlyT 3 true := bent_switches.mpr bent_changes
theorem bent_exact : Exactly (g b).Only 3 :=
  exact_of_oriented bent_changes
    (Game.no_four_from_default bent_regular (shape b) (sooner b) (freeD b))
theorem bent_exactT : Exactly (g b).OnlyT 3 :=
  exact_of_oriented bent_changesT fun h =>
    Game.no_four_from_default bent_regular (shape b) (sooner b) (freeD b) (bent_switches.mp h)

end QR02.Oil.Ex
