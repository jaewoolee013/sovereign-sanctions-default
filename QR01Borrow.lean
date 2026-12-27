import QR01Reply

/-!
# Q-R01, examples with sanction-dependent borrowing

The oil market is that of `Lin.front`: residual demand `4 - p`, free quantity 3. The sanction lasts for both dates and the
sanctioning country has discount factor 1/2, so `T = 3/2`.
-/

open Set

namespace QR01

namespace Lin

/-- Revenue and oil surplus in the linear family. -/
lemma market {l : Lin} (ok : l.Ok) {x : ℝ} (hx : x ∈ Icc 0 l.cap) :
    (World.game l.world l.cap).ρ x = x * (l.A - x) ∧ (World.game l.world l.cap).S x = x + 1 := by
  have reg := world_regular ok
  have hA := ok.capA
  have hp0 : 0 < l.A - x := by linarith [hx.2]
  obtain ⟨-, b, -⟩ := World.price_spec reg hx
  have hu : World.price l.world x = l.A - x :=
    (World.price_unique reg hx (p := l.A - x) (z := 1) hp0 ((buys_iff ok hp0 (by linarith [hx.1]) 1).2 rfl)
      (by show (1:ℝ) + (l.A - (l.A - x) - 1) = x; ring)).symm
  have hz : World.bought l.world x = 1 := by
    rw [hu] at b
    exact (buys_iff ok hp0 (by linarith [hx.1]) _).1 b
  constructor
  · show World.price l.world x * x - 0 = _
    rw [hu]; ring
  · show (l.A + 1) * min (World.bought l.world x) 1 - World.price l.world x * World.bought l.world x = x + 1
    rw [hz, hu, min_self]; ring

/-- To show that `r` is the only outcome it is enough to compare one play with all others. -/
lemma reply_only {l : Lin} (ok : l.Ok) {d : Roller} (hd : d.Ok) {T L η xs : ℝ} {r : Bool} (hx : xs ∈ Icc 0 l.cap)
    (hr : if r then d.vs ≤ xs * (l.A - xs) else xs * (l.A - xs) ≤ d.vs)
    (h1 : ∀ x ∈ Icc 0 l.cap, (if r then d.vs ≤ x * (l.A - x) else x * (l.A - x) ≤ d.vs) →
      T * x + (if r then L else 0) - η * d.reply.war r (x * (l.A - x)) ≤ T * xs + (if r then L else 0) - η * d.reply.war r (xs * (l.A - xs)))
    (h2 : ∀ x ∈ Icc 0 l.cap, (if !r then d.vs ≤ x * (l.A - x) else x * (l.A - x) ≤ d.vs) →
      T * x + (if !r then L else 0) - η * d.reply.war (!r) (x * (l.A - x)) < T * xs + (if r then L else 0) - η * d.reply.war r (xs * (l.A - xs))) :
    (l.world.withReply l.cap d.reply T L).Only η r := by
  have hv : ∀ {x}, x ∈ Icc 0 l.cap → 0 ≤ x * (l.A - x) := fun {x} hx => mul_nonneg hx.1 (by linarith [hx.2, ok.capA])
  have adm : ∀ x s, (l.world.withReply l.cap d.reply T L).Adm x s ↔
      x ∈ Icc 0 l.cap ∧ if s then d.vs ≤ x * (l.A - x) else x * (l.A - x) ≤ d.vs := by
    intro x s
    show x ∈ Icc 0 l.cap ∧ d.reply.Best s ((World.game l.world l.cap).ρ x) ↔ _
    refine and_congr_right fun hx => ?_
    rw [(market ok hx).1, Roller.reply_iff hd (hv hx)]
  have pay : ∀ x s, x ∈ Icc 0 l.cap → (l.world.withReply l.cap d.reply T L).pay η x s =
      T + (T * x + (if s then L else 0) - η * d.reply.war s (x * (l.A - x))) := by
    intro x s hx
    show T * (World.game l.world l.cap).S x + (if s then L else 0) - η * d.reply.war s ((World.game l.world l.cap).ρ x) = _
    rw [(market ok hx).1, (market ok hx).2]; ring
  have a0 := (adm xs r).2 ⟨hx, hr⟩
  refine ⟨⟨xs, a0, fun x' r' hx' => ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := (adm x' r').1 hx'
    rw [pay _ _ a, pay _ _ hx]
    by_cases e : r' = r
    · subst e; linarith [h1 x' a b]
    · have : r' = !r := (show ∀ s t : Bool, ¬ s = t → s = !t by decide) r' r e
      subst this; linarith [h2 x' a b]
  · rintro ⟨x', hx', H⟩
    obtain ⟨a, b⟩ := (adm x' (!r)).1 hx'
    have := H _ _ a0
    rw [pay _ _ a, pay _ _ hx] at this
    linarith [h2 x' a b]

/-- Credit-dependent debtor: new debt 2 at the point of indifference, later cost of default 1. -/
noncomputable def credit : Roller := ⟨2, 2, 5 / 4, 1 / 4, 1, 1 / 2, 3 / 4, 1 / 2⟩

lemma credit_ok : credit.Ok := by constructor <;> norm_num [credit]

lemma credit_vs : credit.vs = 2 := by norm_num [credit, Roller.vs]

/-- With this debtor the outcome changes exactly once, from repayment to default. -/
theorem credit_once :
    ((front 1).world.withReply 3 credit.reply (3 / 2) (1 / 4)).Only 0 true ∧ ((front 1).world.withReply 3 credit.reply (3 / 2) (1 / 4)).Only 10 false ∧
    ¬ Changes ((front 1).world.withReply 3 credit.reply (3 / 2) (1 / 4)).Only 1 false ∧
    ¬ Changes ((front 1).world.withReply 3 credit.reply (3 / 2) (1 / 4)).Only 2 true := by
  have ok := front_ok (α := 1) (by norm_num)
  have reg := world_regular ok
  refine ⟨?_, ?_, (World.roller_bounds reg credit_ok (T := 3 / 2) (L := 1 / 4) (by norm_num) (by norm_num)).1 (Or.inr ?_)⟩
  · refine reply_only ok credit_ok (xs := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [credit_vs, front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, zero_mul, sub_zero]
    · linarith
    · linarith
  · refine reply_only ok credit_ok (xs := 0) ⟨le_rfl, by norm_num [front]⟩ (by norm_num [credit_vs, front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      rw [credit_vs] at hr <;>
      simp only [front, credit, Roller.reply, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · nlinarith
  · rw [credit_vs]; norm_num [credit]

/-- New debt 2 at the point of indifference, later cost of default 6. -/
noncomputable def credit2 : Roller := ⟨6, 65 / 4, 9 / 2, 1, 6, 1 / 2, 3 / 4, 1 / 10⟩

lemma credit2_ok : credit2.Ok := by constructor <;> norm_num [credit2]

lemma credit2_vs : credit2.vs = 15 / 4 := by norm_num [credit2, Roller.vs]

/-- Default, repayment, default also occurs with borrowing after repayment. -/
theorem credit_twice : ((front 1).world.withReply 3 credit2.reply (3 / 2) (1 / 4)).Only 0 false ∧
    ((front 1).world.withReply 3 credit2.reply (3 / 2) (1 / 4)).Only 1 true ∧ ((front 1).world.withReply 3 credit2.reply (3 / 2) (1 / 4)).Only 3 false := by
  have ok := front_ok (α := 1) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine reply_only ok credit2_ok (xs := 3) ⟨by norm_num, le_rfl⟩ (by norm_num [credit2_vs, front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      simp only [credit2_vs, front, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, zero_mul, sub_zero] at hr ⊢
    · linarith
    · have : x ≤ 5 / 2 := by nlinarith
      linarith
  · refine reply_only ok credit2_ok (xs := 5 / 2) ⟨by norm_num, by norm_num [front]⟩ (by norm_num [credit2_vs, front]) (fun x hx hr => ?_)
      (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      rw [credit2_vs] at hr <;>
      simp only [front, credit2, Roller.reply, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
  · refine reply_only ok credit2_ok (xs := 0) ⟨le_rfl, by norm_num [front]⟩ (by norm_num [credit2_vs, front]) (fun x hx hr => ?_) (fun x hx hr => ?_) <;>
      obtain ⟨a, b⟩ := hx <;> change x ≤ 3 at b <;>
      rw [credit2_vs] at hr <;>
      simp only [front, credit2, Roller.reply, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hr ⊢
    · nlinarith [mul_nonneg a (sub_nonneg.2 b)]
    · have : x ≤ 5 / 2 := by nlinarith
      nlinarith

end Lin

end QR01
