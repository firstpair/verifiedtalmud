import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:12:3. Rav’s ruling as transmitted by Rabbi Yose son of Rabbi Abun treats warning both parties to a prohibited match differently from reversing their eligibility roles.
MODEL: Restrict attention to this priestly status prohibition. Compare with the rejected symmetric reading of the doubled warning.
-/
namespace Talmud.DirectionOfWarning
open Catalog

def test (v : Person) (symmetric manQualified womanQualified : Prop) := v=«rav» ∧ ((manQualified ∧ ¬womanQualified) ∨ (symmetric ∧ womanQualified ∧ ¬manQualified))

theorem criterion (m w : Prop) :
    test «rav» True m w ∧ ¬test «rav» False m w ↔ w ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m w : Prop) :
    (test «rav» False m w ∨ test «rav» False w m) ↔ test «rav» True m w := by
  simp [test] at * <;> grind

end Talmud.DirectionOfWarning
