import QR01Audit
import QR02CellsSharp
import QR02Endless
import QR02ExistClosed
import QR02ExistMirror
import QR02IslandsLeft
import QR02PermitExample
import QR02Persist
import QR02SwitchActive
import QR02Ties

/-! Complete Q-R02 import surface and the strengthened sharpness quantifiers.
The integer witness and the small free-revenue argument reuse QR01Main.unbounded.
The new existence result is uniform in the weight for this very same economy. -/
open Set
namespace QR01
open World

theorem unbounded_total {ε : ℝ} (hε : 0 < ε) : ∃ (W : World) (pf xf zf : ℝ), W.Regular pf xf zf ∧ W.Strict ∧ W.D.κ < W.D.φ0 ∧
    ¬ W.Free pf xf true ∧ pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε ∧
    (∀ η : ℝ, 0 ≤ η → ∃ r q p x z, W.OptT η q p x z r) ∧ ∀ n r, Changes W.Only n r ∧ Changes W.OnlyT n r := by
  obtain ⟨a, ha, ha1, hae⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ^ 2 / 4 ≤ ε := by
    refine ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, ?_⟩
    have h1 : 0 < min 1 ε := lt_min one_pos hε
    nlinarith [min_le_left 1 ε, min_le_right 1 ε]
  let W := endless a
  let pf := 3 - a
  let xf := dem (3 - a)
  let zf := (1:ℝ)
  obtain ⟨h, h1, -, h3, hG, h4, h5, h6⟩ := endless_facts ha ha1
  have hG' : W.G = id := funext hG
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / a)
  have key : ∀ k : ℕ, N ≤ k → (Even k → W.Only k false ∧ W.OnlyT k false) ∧ (Odd k → W.Only k true ∧ W.OnlyT k true) := fun k hk => by
    obtain ⟨c1, c2, c3⟩ := h6 k (hN.trans (Nat.cast_le.2 hk))
    exact ⟨fun e => ⟨c1 e, onlyT_of c3 (c1 e)⟩, fun e => ⟨c2 e, onlyT_of c3 (c2 e)⟩⟩
  have hfree : pf * xf - W.C xf ≤ W.D.φ0 - W.D.κ + ε := by
    -- without sanctions the debtor has some optimal decision, so the bound on revenue applies
    have reg := game_regular h
    rcases Game.adm_nonempty reg _ (Game.mem_x0 reg) with H | H
    · exact absurd ((free_iff h true).1 H.2) h4
    · have := (h5 _ _ _ _ _ (play_of_adm h H)).2
      change W.price xf * xf - W.C xf ≤ _ at this
      rw [price_free h] at this
      linarith
  refine ⟨W, pf, xf, zf, h, ⟨by rw [hG']; exact strictMono_id, by rw [hG']; exact continuous_id, h3⟩, h1, h4, hfree, (endless_sharp ha ha1).1, fun n r => ?_⟩
  -- an index shift with the right parity
  obtain ⟨M, hM, hpar⟩ : ∃ M, N ≤ M ∧ (Even M ↔ r = false) := by
    cases r
    · exact ⟨2 * N, by omega, by simp⟩
    · exact ⟨2 * N + 1, by omega, by simp⟩
  have val : ∀ i : ℕ, W.Only ((i + M : ℕ) : ℝ) (if Even i then r else !r) ∧ W.OnlyT ((i + M : ℕ) : ℝ) (if Even i then r else !r) := by
    intro i
    obtain ⟨k1, k2⟩ := key (i + M) (by omega)
    cases r
    · have hE : Even M := hpar.2 rfl
      rcases Nat.even_or_odd i with e | e
      · rw [ite_eq_left e]; exact k1 (e.add hE)
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]; exact k2 (e.add_even hE)
    · have hO : Odd M := Nat.not_even_iff_odd.1 fun e => absurd (hpar.1 e) (by decide)
      rcases Nat.even_or_odd i with e | e
      · rw [ite_eq_left e]; exact k2 (e.add_odd hO)
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)]; exact k1 (e.add_odd hO)
  exact ⟨⟨fun i => ((i + M : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega : i + M < j + M), Nat.cast_nonneg _, fun i _ => (val i).1⟩,
    ⟨fun i => ((i + M : ℕ) : ℝ), fun i j hij _ => Nat.cast_lt.2 (by omega : i + M < j + M), Nat.cast_nonneg _, fun i _ => (val i).2⟩⟩

end QR01
