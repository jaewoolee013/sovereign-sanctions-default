import QR01Endless
/- V01 independent replacement of the oscillatory revenue schedule.
This file proves the algebra and interpolation, not the World embedding. -/
namespace Review.Grid
noncomputable section
def node (i : ℝ) := 2 / i
def base (i : ℝ) := 1 / i^2
def radius (i : ℝ) := 4 / (75*i^4)
def gap (k s v : ℝ) := v - s / k + 1 / k^2

theorem separation (i k : ℝ) (hi : 2 ≤ i) (hk : 2 ≤ k)
    (d : i + 1 ≤ k ∨ k + 1 ≤ i) :
    0 < gap k (node i) (base i - radius i) := by
  have pi : 0 < i := by linarith
  have pk : 0 < k := by linarith
  have key : k^2 ≤ (2*i*(k-i))^2 := by
    rcases d with d|d
    · have b : k ≤ 2*i*(k-i) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ k-i-1 by linarith)]
      nlinarith
    · have b : 2*i*(k-i) ≤ -k := by nlinarith
      nlinarith
  have z : 0 < 75*(i*(k-i))^2-4*k^2 := by nlinarith [sq_pos_of_pos pk]
  have e : gap k (node i) (base i - radius i) =
      (75*(i*(k-i))^2-4*k^2)/(75*i^4*k^2) := by
    unfold gap node base radius
    field_simp
    ring
  rw [e]
  exact div_pos z (by positivity)

theorem sign (k : ℝ) (hk : 2 ≤ k) :
    gap k (node k) (base k + radius k) = radius k ∧
    gap k (node k) (base k - radius k) = -radius k ∧ 0 < radius k := by
  have pk : 0 < k := by linarith
  unfold gap node base radius
  refine ⟨?_,?_,by positivity⟩ <;> field_simp <;> ring

theorem higher (i k : ℝ) (hi : 2 ≤ i) (hk : 2 ≤ k) :
    0 < gap k (node i) (base i + radius i) := by
  have pi : 0 < i := by linarith
  have pk : 0 < k := by linarith
  have eq : gap k (node i) (base i + radius i) = (1/i-1/k)^2+radius i := by
    unfold gap node base
    field_simp
    ring
  rw [eq]
  unfold radius
  positivity

theorem increasing (i : ℝ) (hi : 2 ≤ i) :
    0 < base i - radius i ∧ base (i+1) + radius (i+1) < base i - radius i := by
  have pi : 0 < i := by linarith
  have p : 0 < i+1 := by linarith
  unfold base radius
  constructor
  · field_simp
    nlinarith
  · field_simp
    have a : 0 < i^5 := by positivity
    have b : 0 < i^3 := by positivity
    have c : i^2 ≤ i^4 := by nlinarith [show 1 ≤ i^2 by nlinarith]
    nlinarith

theorem segment {k x y u v w : ℝ} (a : 0 < gap k x u) (b : 0 < gap k y v)
    (lo : 0 ≤ w) (hi : w ≤ 1) :
    0 < gap k ((1-w)*x+w*y) ((1-w)*u+w*v) := by
  have e : gap k ((1-w)*x+w*y) ((1-w)*u+w*v) =
      (1-w)*gap k x u + w*gap k y v := by unfold gap; ring
  rw [e]
  rcases lt_or_eq_of_le hi with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a) (mul_nonneg lo b.le)
  · simpa [h] using b
#print axioms separation
#print axioms sign
#print axioms higher
#print axioms increasing
#print axioms segment
end
end Review.Grid
