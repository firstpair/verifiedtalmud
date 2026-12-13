import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:12-17. Rava and Abaye disagree on moving a utensil for its place, with a loose shoe escaping the issue.
MODEL: Let l mean removal without movement, b a permitted use of the object itself and p a need for its place. Model the movement issue alone, before the separate attribution of the loose-shoe teaching.
-/
namespace Talmud.ShoeLastMovement
open Catalog

def test (v : Person) (l b p : Prop) := (v=«rava» ∧ (l ∨ b ∨ p)) ∨ (v=«abaye» ∧ (l ∨ b))

theorem criterion (l b p : Prop) :
    test «rava» l b p ∧ ¬test «abaye» l b p ↔ ¬l ∧ ¬b ∧ p := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (b p : Prop) :
    (test «abaye» True b p ∧ ¬test «abaye» False b p) ∧ test «rava» False b p ↔ ¬b ∧ p := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.ShoeLastMovement
