import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 4a:12-14. Shmuel excludes liability for rulings against a point admitted by the Sadducees. Two suggested readings encounter textual objections.
MODEL: Test survival of this necessary filter alone for the two alternatives.
-/
namespace Talmud.ExplicitTextFilter
open Catalog

def test (v : Person) (a b : Prop) := v=«shmuel-(amora)» ∧ (¬a ∨ ¬b)

theorem criterion (a b : Prop) :
    ¬test «shmuel-(amora)» a b ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «shmuel-(amora)» a b ∧ ¬test «shmuel-(amora)» True b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

end Talmud.ExplicitTextFilter
