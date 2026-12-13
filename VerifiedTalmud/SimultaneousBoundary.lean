import VerifiedTalmud.Catalog
/-! 99b:8. DILEMMA The two questions exchange the before and after depths. No legal answer is assumed. -/
namespace Talmud.SimultaneousBoundary
open Catalog

def changes (p : Person) (before next : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ ((before = 9 ∧ next = 10) ∨ (before = 10 ∧ next = 9))

theorem opposition (a b : Nat) (h : changes «rabbi-yochanan-b-napacha» a b) :
    (10 ≤ a ↔ ¬10 ≤ b) ∧ (a+b = 19) := by unfold changes at h; omega

theorem recover (a b : Nat) : changes «rabbi-yochanan-b-napacha» a b ↔ a+b = 19 ∧ a ≤ 10 ∧ b ≤ 10 := by
  simp [changes]; omega

theorem reverse (a b : Nat) (h : changes «rabbi-yochanan-b-napacha» a b) : changes «rabbi-yochanan-b-napacha» b a := by
  rw [recover] at h ⊢; omega

end Talmud.SimultaneousBoundary
