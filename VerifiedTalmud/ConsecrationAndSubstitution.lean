import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 12a:17-19. Rabbi Yohanan’s two-owner case yields sanctity without presentability and the same status for the substitute.
MODEL: Use flags for sanctity and presentability of original and substitute after full acquisition. Model preservation of status under one substitution and initial rejection.
-/
namespace Talmud.ConsecrationAndSubstitution
open Catalog

def test (v : Person) (s p a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (s ∧ ¬p ∧ (s ↔ a) ∧ (p ↔ b))

theorem criterion (s p a b : Prop) (h : test «rabbi-yochanan-b-napacha» s p a b) :
    a ∧ ¬b ∧ ¬(a → b) := by
  simp [test] at * <;> grind

theorem boundary (s p a b : Prop) (h : test «rabbi-yochanan-b-napacha» s p a b) :
    ¬test «rabbi-yochanan-b-napacha» s p a True ∧ ¬test «rabbi-yochanan-b-napacha» s p False b := by
  simp [test] at * <;> grind

end Talmud.ConsecrationAndSubstitution
