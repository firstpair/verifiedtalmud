import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 34a:7. Rabbi Yose bar Hanina retains the deceased student’s favorable position despite possible retraction.
MODEL: Compare crediting the actual position with omitting it. Count only strict numerical advantage in this abstraction, not the rules for conviction.
-/
namespace Talmud.DeceasedAcquittalCount
open Catalog

def test (v : Person) (z : Prop) (a b : Nat) := v=«rabbi-yose-b-chanina» ∧ ((z ∧ b<a+1) ∨ (¬z ∧ b<a))

theorem criterion (a b : Nat) :
    test «rabbi-yose-b-chanina» True a b ∧ ¬test «rabbi-yose-b-chanina» False a b ↔ a=b := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) :
    (test «rabbi-yose-b-chanina» True (a+k) b ∧ ¬test «rabbi-yose-b-chanina» False a b) ↔ a≤b ∧ b-a≤k := by
  simp [test] at * <;> omega

end Talmud.DeceasedAcquittalCount
