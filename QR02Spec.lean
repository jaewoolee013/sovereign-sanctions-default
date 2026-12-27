import QR01Controls
open Set
namespace QR01
namespace Game
variable (g : Game)
def OutT (η : ℝ) (r : Bool) : Prop := ∃ x, g.OptT η x r
def OnlyT (η : ℝ) (r : Bool) : Prop := g.OutT η r ∧ ¬ g.OutT η (!r)
def ExistsT (η : ℝ) : Prop := ∃ r, g.OutT η r
def BothT (η : ℝ) : Prop := g.OutT η true ∧ g.OutT η false

theorem statesT (η : ℝ) :
    g.OnlyT η true ∨ g.OnlyT η false ∨ g.BothT η ∨ ¬ g.ExistsT η := by
  by_cases h : g.OutT η true
  · by_cases k : g.OutT η false
    · exact Or.inr (Or.inr (Or.inl ⟨h,k⟩))
    · exact Or.inl ⟨h,k⟩
  · by_cases k : g.OutT η false
    · exact Or.inr (Or.inl ⟨k,h⟩)
    · right; right; right
      rintro ⟨r,hr⟩
      cases r
      · exact k hr
      · exact h hr

theorem admT_single {x : ℝ} {r s : Bool} (hr : g.AdmT x r) (hs : g.AdmT x s) : r = s := by
  cases r <;> cases s <;> simp_all [AdmT]
end Game

def Exactly (O : ℝ → Bool → Prop) (n : ℕ) : Prop :=
  (∃ r, Changes O n r) ∧ ∀ r, ¬ Changes O (n+1) r

theorem exact_of_oriented {O : ℝ → Bool → Prop} {n : ℕ} {r : Bool}
    (h : Changes O n r) (hn : ¬ Changes O n (!r)) : Exactly O n := by
  refine ⟨⟨r,h⟩,fun b hb => ?_⟩
  by_cases e : b = r
  · subst b; exact hn hb.tail
  · have he : b = !r := by cases b <;> cases r <;> simp_all
    subst b; exact hn (hb.mono (Nat.le_succ n))
end QR01
