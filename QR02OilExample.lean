import QR02OilGame
import QR01Main
import QR02ExistEdge
import QR02SwitchCore

/-!
An oil economy with responsive demand on both sides of the border. Its
unsanctioned exports equal four. At two the debtor is indifferent. We retain
all primitives except the damage function when comparing the two examples.
-/
noncomputable section
open Set QR01
namespace QR02.Oil.Ex

def w : Oil := ⟨41/2, 53/2, 1/2, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

/-- Only the debtor component is used. The oil market is the new one. -/
def l : Lin := ⟨53/2, 4, 31, -30, 1, 27, 30, 1/2, 13/64⟩

def g (G : ℝ → ℝ) := w.game l.debtor G (13/4)

def b := QR02.Switch.bump 28

lemma ok : l.Ok := by constructor <;> norm_num [l]

lemma claim : l.α * (l.debtor.κ + (1/2)*l.debtor.B) = 13/4 := by
  norm_num [l,Lin.debtor]

lemma xf_eq : w.xf = 4 := by norm_num [w,xf]
lemma revenue_eq (x : ℝ) : w.revenue x = 65*x/4-11*x^2/8 := by
  unfold revenue price cost w
  simp only
  ring

lemma surplus_eq (x : ℝ) : w.surplus x = x^2/4 := by
  unfold surplus w
  simp only
  ring

lemma revenue_mono : StrictMonoOn w.revenue (Icc 0 w.xf) :=
  w.revenue_strict_iff.mpr (by norm_num [w])

variable (G : ℝ → ℝ)

lemma regular (hG : Monotone G) : (g G).Regular :=
  w.game_regular (Lin.debtor_regular ok) hG (by norm_num)

lemma scont : ContinuousOn (g G).S (Icc 0 (g G).x0) :=
  w.surplus_cont.continuousOn

lemma shape : (g G).Shape := w.game_shape _ _ _

lemma sooner : (g G).D.κ < (g G).D.φ0 := by
  change l.debtor.κ < l.debtor.φ0
  norm_num [l,Lin.debtor]

lemma bestR {x : ℝ} (hx : x ∈ Icc 0 w.xf) :
    (g G).D.Best true ((g G).res x) ↔ x ≤ 2 := by
  change l.debtor.Best true (l.debtor.y0 + w.revenue x) ↔ _
  rw [Lin.best_iff ok (w.revenue_nonneg hx)]
  have h2 : (2:ℝ) ∈ Icc 0 w.xf := by rw [xf_eq]; constructor <;> norm_num
  have hm := revenue_mono.le_iff_le hx h2
  rw [revenue_eq 2] at hm
  norm_num [l] at hm ⊢
  rw [← hm]
  constructor <;> intro h <;> linarith

lemma bestD {x : ℝ} (hx : x ∈ Icc 0 w.xf) :
    (g G).D.Best false ((g G).res x) ↔ 2 ≤ x := by
  change l.debtor.Best false (l.debtor.y0 + w.revenue x) ↔ _
  rw [Lin.best_iff ok (w.revenue_nonneg hx)]
  have h2 : (2:ℝ) ∈ Icc 0 w.xf := by rw [xf_eq]; constructor <;> norm_num
  have hm := revenue_mono.le_iff_le h2 hx
  rw [revenue_eq 2] at hm
  norm_num [l] at hm ⊢
  rw [← hm]

lemma admR {x : ℝ} : (g G).Adm x true ↔ 0 ≤ x ∧ x ≤ 2 := by
  constructor
  · intro h
    exact ⟨h.1.1,(bestR G h.1).mp h.2⟩
  · rintro ⟨hx,hy⟩
    have h : x ∈ Icc 0 w.xf := ⟨hx,by rw [xf_eq]; linarith⟩
    exact ⟨h,(bestR G h).mpr hy⟩

lemma admD {x : ℝ} : (g G).Adm x false ↔ 2 ≤ x ∧ x ≤ 4 := by
  constructor
  · intro h
    have hx : x ≤ w.xf := h.1.2
    rw [xf_eq] at hx
    exact ⟨(bestD G h.1).mp h.2,hx⟩
  · rintro ⟨hx,hy⟩
    have h : x ∈ Icc 0 w.xf := ⟨by linarith,by rwa [xf_eq]⟩
    exact ⟨h,(bestD G h).mpr hx⟩

lemma admDT {x : ℝ} : (g G).AdmT x false ↔ 2 < x ∧ x ≤ 4 := by
  constructor
  · intro h
    have hx : x ≤ w.xf := h.1.2
    rw [xf_eq] at hx
    have hn : ¬ (g G).D.Best true ((g G).res x) := h.2
    exact ⟨lt_of_not_ge (fun e => hn ((bestR G h.1).mpr e)),hx⟩
  · rintro ⟨hx,hy⟩
    have h : x ∈ Icc 0 w.xf := ⟨by linarith,by rwa [xf_eq]⟩
    exact ⟨h,fun e => hx.not_ge ((bestR G h).mp e)⟩

lemma freeD : ¬ (g G).D.Best true ((g G).res (g G).x0) := by
  intro h
  have hx := (admR G (x := w.xf)).mp ⟨⟨w.xf_pos.le,le_rfl⟩,h⟩
  rw [xf_eq] at hx
  linarith

lemma payR (η x : ℝ) :
    (g G).pay η x true = x^2/4 + 13/4 - η*G (31 + w.revenue x) := by
  simp only [Game.pay, Game.claim, Game.harm, Game.res, Debtor.war, Debtor.now, g,
    game, Lin.debtor, l, ite_true, surplus_eq]
  ring_nf

lemma payD (η x : ℝ) :
    (g G).pay η x false = x^2/4 - η*G (1 + w.revenue x) := by
  simp only [Game.pay, Game.claim, Game.harm, Game.res, Debtor.war, Debtor.now, g,
    game, Lin.debtor, l, Bool.false_eq_true, ite_false, surplus_eq]
  ring_nf

lemma Rle {x η M : ℝ} (hG : ∀ t, t ≤ G t) (hη : 0 ≤ η)
    (h : (g G).Adm x true) (h0 : 13/4 - 31*η ≤ M) (h2 : 17/4 - 58*η ≤ M) :
    (g G).pay η x true ≤ M := by
  obtain ⟨hx,hy⟩ := (admR G).mp h
  rw [payR]
  have k := mul_le_mul_of_nonneg_left (hG (31+w.revenue x)) hη
  rw [revenue_eq] at k ⊢
  have hs : 0 ≤ x*(2-x)*(2+11*η) := mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)
  linarith only [k,hs,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left h2 hx]

lemma Dle {x η M : ℝ} (hG : ∀ t, t ≤ G t) (hη : 0 ≤ η)
    (h : (g G).Adm x false) (h2 : 1 - 28*η ≤ M) (h4 : 4 - 44*η ≤ M) :
    (g G).pay η x false ≤ M := by
  obtain ⟨hx,hy⟩ := (admD G).mp h
  rw [payD]
  have k := mul_le_mul_of_nonneg_left (hG (1+w.revenue x)) hη
  rw [revenue_eq] at k ⊢
  have hs : 0 ≤ (x-2)*(4-x)*(2+11*η) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith only [k,hs,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hx)]

lemma Dlt {x η M : ℝ} (hG : ∀ t, t ≤ G t) (hη : 0 ≤ η)
    (h : (g G).AdmT x false) (h2 : 1 - 28*η ≤ M) (h4 : 4 - 44*η < M) :
    (g G).pay η x false < M := by
  obtain ⟨hx,hy⟩ := (admDT G).mp h
  rw [payD]
  have k := mul_le_mul_of_nonneg_left (hG (1+w.revenue x)) hη
  rw [revenue_eq] at k ⊢
  have hs : 0 ≤ (x-2)*(4-x)*(2+11*η) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith only [k,hs,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy),
    mul_lt_mul_of_pos_left h4 (sub_pos.mpr hx)]

lemma onlyR {η x : ℝ} (hG : ∀ t, t ≤ G t) (hη : 0 ≤ η)
    (ha : (g G).Adm x true) (h2 : 1 - 28*η < (g G).pay η x true)
    (h4 : 4 - 44*η < (g G).pay η x true)
    (hex : (g G).Out η true ∨ (g G).Out η false) : (g G).Only η true := by
  have hn : ¬ (g G).Out η false := by
    rintro ⟨y,hy⟩
    exact (max_lt h2 h4).not_ge ((hy.2 _ _ ha).trans
      (Dle G hG hη hy.1 (le_max_left _ _) (le_max_right _ _)))
  exact ⟨hex.resolve_right hn,hn⟩

lemma onlyD {η x : ℝ} (hG : ∀ t, t ≤ G t) (hη : 0 ≤ η)
    (ha : (g G).Adm x false) (h0 : 13/4 - 31*η < (g G).pay η x false)
    (h2 : 17/4 - 58*η < (g G).pay η x false)
    (hex : (g G).Out η true ∨ (g G).Out η false) : (g G).Only η false := by
  have hn : ¬ (g G).Out η true := by
    rintro ⟨y,hy⟩
    exact (max_lt h0 h2).not_ge ((hy.2 _ _ ha).trans
      (Rle G hG hη hy.1 (le_max_left _ _) (le_max_right _ _)))
  exact ⟨hex.resolve_left hn,hn⟩

lemma witnesses (hG : ∀ t, t ≤ G t) (hm : Monotone G) (hc : Continuous G)
    (hi : ∀ x : ℝ, 29 ≤ x → G x = x) (hb : G 28 ≤ 29) :
    Changes (g G).Only 3 true := by
  have hex {η : ℝ} (he : 0 ≤ η) := Game.exists_opt (regular G hm) (scont G) hc he
  refine changes_three (a := 0) (b := 1/25) (c := 1/5) (d := 2)
    le_rfl (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · apply onlyR G hG le_rfl ((admR G (x := 2)).mpr (by constructor <;> norm_num))
      _ _ (hex le_rfl) <;> norm_num [payR]
  · apply onlyD G hG (by norm_num : (0:ℝ) ≤ 1/25)
      ((admD G (x := 4)).mpr (by constructor <;> norm_num)) _ _ (hex (by norm_num))
    all_goals norm_num [payD,revenue_eq,hi 44 (by norm_num)]
  · apply onlyR G hG (by norm_num : (0:ℝ) ≤ 1/5)
      ((admR G (x := 0)).mpr (by constructor <;> norm_num)) _ _ (hex (by norm_num))
    all_goals norm_num [payR,revenue_eq,hi 31 (by norm_num)]
  · apply onlyD G hG (by norm_num : (0:ℝ) ≤ 2)
      ((admD G (x := 2)).mpr (by constructor <;> norm_num)) _ _ (hex (by norm_num))
    all_goals norm_num [payD,revenue_eq]; linarith

theorem linear_changes : Changes (g id).Only 3 true :=
  witnesses id (fun _ => le_rfl) monotone_id continuous_id (fun _ _ => rfl) (by norm_num)

theorem bent_changes : Changes (g b).Only 3 true :=
  witnesses b (QR02.Switch.bump_ge _) (QR02.Switch.bump_strictMono _).monotone
    (QR02.Switch.bump_continuous _) (fun _ h => QR02.Switch.bump_hi (by linarith))
    (by unfold b; rw [QR02.Switch.bump_mid le_rfl (by norm_num)]; norm_num)

end QR02.Oil.Ex
