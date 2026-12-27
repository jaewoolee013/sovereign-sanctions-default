import QR02Front
import QReview
import BackThree
import Tangency
import Grid
namespace QR01.Lin
noncomputable def freeTie : Lin := {back with rh := 3}
lemma freeTie_ok : freeTie.Ok := by constructor <;> norm_num [freeTie,back]

theorem freeTie_exact :
    freeTie.world.Regular 1 3 1 ∧ freeTie.world.Free 1 3 true ∧ freeTie.world.Free 1 3 false ∧
    Exactly freeTie.world.Only 2 ∧ Exactly freeTie.world.OnlyT 0 := by
  have reg := world_regular freeTie_ok
  have e : freeTie.A - freeTie.cap = 1 := by norm_num [freeTie,back]
  have hr := (free_iff_lin freeTie_ok true).mpr (by norm_num [freeTie,back])
  have hd := (free_iff_lin freeTie_ok false).mpr (by norm_num [freeTie,back])
  rw [e] at reg hr hd
  have hk : freeTie.world.D.κ < freeTie.world.D.φ0 := by norm_num [freeTie,back,world,debtor]
  have h0 : freeTie.world.Only 0 true := by
    refine only_of freeTie_ok (xs:=3) ⟨by norm_num,le_rfl⟩ (by norm_num [freeTie,back])
      (fun x hx hy => ?_) (fun x hx hy => ?_) <;>
      obtain ⟨a,b⟩ := hx <;> change x ≤ 3 at b <;>
      norm_num [linPay,freeTie,back] <;> linarith
  have h1 : freeTie.world.Only 1 false := by
    refine only_of freeTie_ok (xs:=3) ⟨by norm_num,le_rfl⟩ (by norm_num [freeTie,back])
      (fun x hx hy => ?_) (fun x hx hy => ?_) <;>
      obtain ⟨a,b⟩ := hx <;> change x ≤ 3 at b <;>
      norm_num [linPay,freeTie,back] <;> nlinarith
  have h3 : freeTie.world.Only 3 true := by
    refine only_of freeTie_ok (xs:=0) ⟨le_rfl,by norm_num [freeTie,back]⟩ (by norm_num [freeTie,back])
      (fun x hx hy => ?_) (fun x hx hy => ?_) <;>
      obtain ⟨a,b⟩ := hx <;> change x ≤ 3 at b <;>
      norm_num [linPay,freeTie,back] at hy ⊢ <;> nlinarith
  refine ⟨reg,hr,hd,exact_of_oriented
    (changes_two (r:=true) (a:=0) (b:=1) (c:=3) le_rfl (by norm_num) (by norm_num) h0 h1 h3)
    (Review.weakRepay reg hk hr).1, ?_⟩
  refine ⟨⟨true,fun _ => 0,fun _ _ hi hj => by omega, le_rfl, ?_⟩,
    (World.priority_bounds reg).2.2.2.2.1 hk hr strictMono_id⟩
  intro i hi
  have e0 : i = 0 := by omega
  subst i
  simp only [Even.zero,ite_true,World.onlyT_iff reg]
  have h := (World.only_iff reg 0 true).mp h0
  obtain ⟨x,hx⟩ := h.1
  have a := Game.optR_to_priority (World.game_regular reg) hx
  refine ⟨⟨x,a⟩,?_⟩
  rintro ⟨y,hy⟩
  exact h.2 ⟨y,Game.admT_adm (World.game_regular reg) hy.1,
    fun _ _ h' => (hx.2 _ _ h').trans (hy.2 _ _ a.1)⟩

end QR01.Lin

namespace Review
open QR01
theorem tangent_priority :
    Exactly (T 0).world.OnlyT 2 ∧ ∀ e : ℝ, 0 < e → ∀ η : ℝ, 0 ≤ η → (T e).world.OnlyT η false := by
  have h := Lin.world_regular (tOk le_rfl)
  have hk : (T 0).world.D.φ0 < (T 0).world.D.κ := by norm_num [T,Lin.world,Lin.debtor]
  have hl : 0 < (T 0).world.claims := by norm_num [T,World.claims,Lin.world,Lin.debtor]
  have hf := mt (Lin.free_iff_lin (tOk le_rfl) true).mp (by norm_num [T])
  refine ⟨exact_of_oriented (r:=false) ?_ ((World.priority_bounds h).2.1 hk hf).1,?_⟩
  · obtain ⟨η,hm,h0,ho⟩ := tangent
    refine ⟨η,hm,h0,fun i hi => ?_⟩
    have hn : 0 ≤ η i := by
      by_cases e : i = 0
      · rwa [e]
      exact h0.trans (hm 0 i (Nat.pos_of_ne_zero e) hi).le
    exact (World.front_transport h hk.le hl hn _).2.mpr (ho i hi)
  · intro e he η hη
    have hn : ¬ ∃ q p x z, (T e).world.OptT η q p x z true := by
      rintro ⟨q,p,x,z,ho⟩
      exact (above he).2.1 _ _ _ _ ho.1.1
    obtain ⟨r,ho⟩ := World.front_exists (above he).1 (by norm_num [T,Lin.world,Lin.debtor]) continuous_id hη
    cases r
    · exact ⟨ho,hn⟩
    · exact (hn ho).elim
end Review
