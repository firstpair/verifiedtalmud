import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 5:4:2. Rabbi Zeira extends the courtyard discussion to the saddle. The text distinguishes warming from two load fittings.
MODEL: Compare the warming rationale alone with both stated qualifications for the cited arrangement.
-/
namespace Talmud.CourtyardSaddleQualification
open Catalog

def test (v : Person) (warm belt lowered strict : Prop) := v=«rav-zera» ∧ warm ∧ (strict → ¬belt ∧ ¬lowered)

theorem criterion (w b l : Prop) :
    test «rav-zera» w b l False ∧ ¬test «rav-zera» w b l True ↔ w ∧ (b ∨ l) := by
  simp [test] at * <;> grind

theorem boundary (w b l : Prop) :
    test «rav-zera» w b l True ↔ test «rav-zera» w b False True ∧ test «rav-zera» w False l True := by
  simp [test] at * <;> grind

end Talmud.CourtyardSaddleQualification
