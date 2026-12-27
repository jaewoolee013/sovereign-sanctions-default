import QR01Game

/-! Elementary tools for the strict-default branch. -/
open Set
namespace QR02.Existence

/-- Order bounds on D extend to its closure. -/
theorem onClosure {D : Set ℝ} {f : ℝ → ℝ} {z : ℝ}
    (hf : ContinuousOn f (closure D)) (hu : ∀ x ∈ D, f x ≤ z) :
    ∀ x ∈ closure D, f x ≤ z := by
  have h : IsClosed (closure D ∩ f ⁻¹' Iic z) :=
    hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hsub : D ⊆ closure D ∩ f ⁻¹' Iic z := fun y hy => ⟨subset_closure hy, hu y hy⟩
  exact fun _ hx => (closure_minimal hsub h hx).2

/-- A continuous objective on the compact closure has supremum on the original set.
    The point a need not belong to that set. -/
theorem peakClosure {D : Set ℝ} {f : ℝ → ℝ} (hc : IsCompact (closure D))
    (hne : D.Nonempty) (hf : ContinuousOn f (closure D)) :
    ∃ a ∈ closure D, IsLUB (f '' D) (f a) := by
  obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn (hne.mono subset_closure) hf
  refine ⟨a, ha, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax (subset_closure hx)
  · intro z hz
    exact onClosure hf (fun x hx => hz ⟨x, hx, rfl⟩) a ha

/-- If a closed cover of a terminal interval contains its endpoints on
    opposite sides, some point at least as far right lies on both sides. -/
theorem meetRight {f x : ℝ} {U V : Set ℝ} (hu : IsClosed U) (hv : IsClosed V)
    (hcov : Icc (0:ℝ) f ⊆ U ∪ V) (hx : x ∈ Icc (0:ℝ) f)
    (hxu : x ∈ U) (hfv : f ∈ V) : ∃ b ∈ U ∩ V, x ≤ b := by
  have hsub : Icc x f ⊆ U ∪ V := fun _ hy => hcov ⟨hx.1.trans hy.1, hy.2⟩
  obtain ⟨b, hb, hbb⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc U V hu hv hsub
    ⟨x, ⟨le_rfl, hx.2⟩, hxu⟩ ⟨f, ⟨hx.2, le_rfl⟩, hfv⟩
  exact ⟨b, hbb, hb.1⟩

/-- Identify the rightmost interface point without maximizing an economic objective. -/
theorem lastEdge {f : ℝ} {U V : Set ℝ} (hu : IsCompact U) (hv : IsClosed V)
    (hsub : U ⊆ Icc (0:ℝ) f) (hcov : Icc (0:ℝ) f ⊆ U ∪ V)
    (hne : U.Nonempty) (hfv : f ∈ V) : ∃ b, IsGreatest U b ∧ b ∈ V := by
  obtain ⟨x, hxu⟩ := hu.exists_isGreatest hne
  obtain ⟨b, hb, hxb⟩ := meetRight hu.isClosed hv hcov (hsub hxu.1) hxu.1 hfv
  exact ⟨b, ⟨hb.1, fun _ hy => (hxu.2 hy).trans hxb⟩, hb.2⟩

/-- The strict inequalities are intentional. Equality at any actual policy closes the gap. -/
theorem affineGap {a b c d l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u)
    (h₁ : a - l * b < c - l * d) (h₂ : a - u * b < c - u * d) :
    a - m * b < c - m * d := by
  rcases le_total b d with hb | hb
  · nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

end QR02.Existence
