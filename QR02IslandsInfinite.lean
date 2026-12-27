import QR02IslandsMarket

/-! The failure set has infinitely many distinct components, each containing
a nondegenerate interval and separated from the next by a nondegenerate interval
of existence. The weights are the original η rather than their reciprocals. -/
noncomputable section
open Set QR01
namespace QR02.Islands

lemma weight_anti {x y : ℝ} (hx : 0 < x) (h : x < y) : weight y < weight x := by
  exact one_div_lt_one_div_of_lt (by linarith : 0 < 8+2*x) (by linarith : 8+2*x < 8+2*y)

lemma invert {a b η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : η ∈ Icc (weight b) (weight a)) : ∃ t ∈ Icc a b, weight t = η := by
  have hp : 0 < η := (show 0 < weight b by unfold weight; positivity).trans_le he.1
  have h1 := (le_div_iff₀ (show 0 < 8+2*a by linarith)).mp he.2
  have h2 := (div_le_iff₀ (show 0 < 8+2*b by linarith)).mp he.1
  refine ⟨(1/η-8)/2,⟨?_,?_⟩,?_⟩
  · have hu := (le_div_iff₀ hp).mpr (by linarith : (8+2*a)*η ≤ 1)
    linarith
  · have hu := (div_le_iff₀ hp).mpr (by linarith : 1 ≤ (8+2*b)*η)
    linarith
  · unfold weight
    rw [show 8+2*((1/η-8)/2) = 1/η by ring,one_div_one_div]

def a (n : ℕ) := weight (33*q n/32)
def b (n : ℕ) := weight (q n)
def c (n : ℕ) := weight (7*q n/8)
def d (n : ℕ) := weight (3*q n/4)

theorem interlace (n : ℕ) :
    0 < a n ∧ a n < b n ∧ b n < c n ∧ c n < d n ∧ d n < a (n+1) ∧
    Icc (a n) (b n) ⊆ market.MissingT ∧
    (∀ η ∈ Icc (c n) (d n), ∃ r q' p x z, market.OptT η q' p x z r) := by
  have hp := qp n
  refine ⟨by unfold a weight; positivity, weight_anti hp (by linarith),
    weight_anti (by linarith) (by linarith), weight_anti (by linarith) (by linarith),
    weight_anti (by linarith [qp (n+1)]) (by rw [qstep]; linarith),?_,?_⟩
  · intro η he
    obtain ⟨t,ht,rfl⟩ := invert hp (by linarith : 0 < 33*q n/32) he
    exact missed n ht
  · intro η he
    obtain ⟨t,ht,rfl⟩ := invert (by linarith : 0 < 3*q n/4) (by linarith : 0 < 7*q n/8) he
    exact attained n ⟨ht.1,by linarith [ht.2]⟩

def component (n : ℕ) := connectedComponentIn market.MissingT (b n)

theorem component_interval (n : ℕ) : Icc (a n) (b n) ⊆ component n := by
  obtain ⟨_,h,_,_,_,hi,_⟩ := interlace n
  exact isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr h.le) hi

lemma component_distinct {m n : ℕ} (h : m < n) : component m ≠ component n := by
  intro e
  obtain ⟨_,hm,hbc,_,_,_,hex⟩ := interlace m
  have h1 : b m ∈ connectedComponentIn market.MissingT (b m) :=
    component_interval m (right_mem_Icc.mpr hm.le)
  have h2 : b n ∈ component m := e.symm ▸
    (component_interval n (right_mem_Icc.mpr (interlace n).2.1.le))
  have hu := qanti.antitone (show m+1 ≤ n from h)
  rw [qstep] at hu
  have hcn : c m < b n := weight_anti (qp n) (by linarith [qp m])
  have hz := isPreconnected_connectedComponentIn.Icc_subset h1 h2
    (show c m ∈ Icc (b m) (b n) from ⟨hbc.le,hcn.le⟩)
  have hch : c m ∈ market.MissingT := connectedComponentIn_subset _ _ hz
  exact hch.2 (hex _ (left_mem_Icc.mpr (interlace m).2.2.2.1.le))

/-- Infinitely many nondegenerate missing components in a regular World. -/
theorem infinite_components :
    Function.Injective component ∧ (Set.range component).Infinite := by
  have hi : Function.Injective component := by
    intro m n he
    rcases lt_trichotomy m n with h|h|h
    · exact absurd he (component_distinct h)
    · exact h
    · exact absurd he.symm (component_distinct h)
  exact ⟨hi,Set.infinite_range_of_injective hi⟩

end QR02.Islands
